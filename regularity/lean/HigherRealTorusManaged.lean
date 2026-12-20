import HigherRealTorusExpense

/-! Separate low-order powers and high-order prices for actual lifts.
The two bounds persist under any fixed number of group operations. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Filter Scene Fourier Fourier.Tower AffinePlot.Sheets

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Scene Ω]
  {n d : ℕ} {g f : Ω → Lifts ι}

structure Managed (d : ℕ) (g : Ω → Lifts ι) : Prop where
  low : ∀ r, ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ x in stage, torusGauge (g x) r ≤ σ x^(2*(d+1))*A
  high : Expense (fun x => torusGauge (g x))

namespace Managed
omit [DecidableEq ι]

lemma bounded (h : Managed d g) (r : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in stage, torusGauge (g x) r ≤ δ := by
  obtain ⟨A,_,e⟩ := h.low r
  filter_upwards [e,tiny (Ω:=Ω) (by omega : 0 < 2*(d+1)) A hd] with _ a b
  exact a.trans b

lemma small (h : Managed d g) : ∀ᶠ x in stage, SmallLift (g x) := by
  filter_upwards [h.bounded 0 (by norm_num : (0:ℝ)<1/4)] with x hx
  exact fun z => ((Fourier.Tame.size _ 0 z).value.trans hx)

lemma selected {a : Ω → Actual ι} (h : Managed d g)
    (he : ∀ᶠ x in stage, (torus ι).ρ (g x) = a x) :
    ∀ᶠ x in stage, Mix.pick (a x) = g x := by
  filter_upwards [h.small,he] with x u e using (torus ι).selected_eq u e

lemma weaken (h : Managed d g) (l : n ≤ d) : Managed n g := by
  refine ⟨fun r => ?_,h.high⟩
  obtain ⟨A,ha,e⟩ := h.low r
  exact ⟨A,ha,e.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (positive x).le (unit x) (by omega)) ha)⟩

lemma one (d : ℕ) : Managed d (fun _ : Ω => (1:Lifts ι)) := by
  constructor
  · intro r
    exact ⟨0,le_rfl,Eventually.of_forall fun _ => by rw [gauge_one,mul_zero]⟩
  · apply Expense.free
    exact Eventually.of_forall fun x r _ => by rw [gauge_one];exact zero_le_one.trans ((env x).Mn r)

lemma mul (a : Managed d g) (b : Managed d f) : Managed d (fun x => g x * f x) := by
  constructor
  · intro r
    obtain ⟨A,ha,u⟩ := a.low r
    obtain ⟨B,hb,v⟩ := b.low r
    refine ⟨cost r A B,by unfold cost;positivity,?_⟩
    filter_upwards [u,v] with x hx hy
    apply (gauge_mul hx hy).trans
    let t := σ x ^ (2*(d+1))
    have ht : 0 ≤ t := (pow_pos (positive x) _).le
    have h₁ : t ≤ 1 := pow_le_one₀ (positive x).le (unit x)
    have h₂ : t*B+1 ≤ B+1 := add_le_add_left (mul_le_of_le_one_left hb h₁) _
    change cost r (t*A) (t*B) ≤ t * cost r A B
    unfold cost
    calc
      _ ≤ (r.factorial:ℝ)*(t*A)*(B+1)^r + t*B := by gcongr
      _ = _ := by ring
  · obtain ⟨C,K,hK,he⟩ := a.high.common b.high
    apply Expense.priced (C:=C) (D:=0) hK (fun r => Fourier.Tame.fee (r-1) 1 2)
      (fun _ => Fourier.Tame.fee_nn zero_le_one _ _)
    filter_upwards [he,a.bounded 1 zero_lt_one,b.bounded 1 zero_lt_one,
      meet (Ω:=Ω) {r:=1}] with x e hg hf hr
    intro r h
    have hp : 1 ≤ r := hr.r.trans h
    have t := Fourier.Tame.word (n:=r-1) zero_lt_one (charge_nn C hK x r)
      [g x,f x] (by
        intro y hy
        rw [Nat.sub_add_cancel hp]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl|rfl
        · exact ⟨hg,(e _ h).1⟩
        · exact ⟨hf,(e _ h).2⟩) (m:=2) le_rfl
    simpa only [Nat.sub_add_cancel hp,List.prod_cons,List.prod_nil,mul_one,pow_zero,inv_one] using t

lemma inv [DecidableEq ι] (a : Managed d g) : Managed d (fun x => (g x)⁻¹) := by
  have sm := a.bounded 1 (by norm_num : (0:ℝ)<1/2)
  have hnn (r) : 0 ≤ inversePrice ι r :=
    (by norm_num : (0:ℝ) ≤ 2).trans (inversePrice_ge _ _)
  constructor
  · intro r
    obtain ⟨A,hA,e⟩ := a.low r
    refine ⟨inversePrice ι r * A,mul_nonneg (hnn _) hA,?_⟩
    filter_upwards [e,sm] with x h h' using
      (inverse_linear h' h).trans_eq (mul_left_comm _ _ _)
  · apply a.high.scale 0 (inversePrice ι) hnn
    filter_upwards [sm] with x hx
    intro r _
    rw [pow_zero,inv_one,mul_one]
    exact inverse_linear hx le_rfl

lemma congr {f : Ω → Lifts ι} (a : Managed d g) (e : ∀ᶠ x in stage, g x = f x) :
    Managed d f := by
  constructor
  · intro r
    obtain ⟨A,hA,t⟩ := a.low r
    exact ⟨A,hA,(e.and t).mono (fun x h => by rw [←h.1];exact h.2)⟩
  · obtain ⟨C,K,hK,t⟩ := a.high
    refine ⟨C,K,hK,?_⟩
    filter_upwards [e,t] with _ he u
    rw [← he];exact u

end Managed
end HaefligerThurston.TorusCalc
