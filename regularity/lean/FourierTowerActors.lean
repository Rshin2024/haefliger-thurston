import FourierTowerAges
/-!
# Uniform old-actor bounds in all spatial orders

Ages cost a finite geometric sum. There is one choice of starting time
for the first derivative chart, independent of all later high orders.
The proof works with the actual multiplication of smooth periodic lifts.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real AffinePlot.Sheets
open scoped Topology ContDiff
variable {ι J I : Type} [Fintype ι] {p : Bootstrap.Parameters}
  {f : Family J p} {V : Row J → Set (Lifts ι)} {ν : J} {A r : ℕ}
  {l : List (Tagged ι)} {δ : ℝ}

def Actor (V : Row J → Set (Lifts ι)) (ν : J) (A : ℕ) (g : Lifts ι) :=
  ∃ l, Aged V ν A l ∧ (elements l).prod = g

def Closed (V : Row J → Set (Lifts ι)) :=
  ∀ q, ∀ g ∈ V q, g⁻¹ ∈ V q

def Budget (A : ℕ) (δ T : ℝ) :=
  (A:ℝ)*(1*exp (-(1/3)*T))*(1-exp (-(1/3)))⁻¹ ≤ log (1+δ)

lemma budget_eventually (A : ℕ) (h : 0<δ) : ∀ᶠ T in atTop, Budget A δ T := by
  have ha := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<1/3)
  have e : Tendsto (fun T : ℝ => exp (-(1/3)*T)) atTop (𝓝 0) := by
    simpa only [neg_mul,Function.comp_def,id_eq] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ha
  have hw := ((e.const_mul (1:ℝ)).const_mul (A:ℝ)).mul_const (1-exp (-(1/3)))⁻¹
  rw [mul_zero,mul_zero,zero_mul] at hw
  exact hw.eventually_le_const (log_pos (by linarith))

lemma Actor.inv (h : Closed V) {g : Lifts ι} (u : Actor V ν A g) : Actor V ν A g⁻¹ := by
  obtain ⟨w,hw,rfl⟩ := u
  let rev := fun z : Tagged ι => (z.1,z.2⁻¹)
  refine ⟨w.reverse.map rev,⟨?_,?_⟩,?_⟩
  · intro i
    simpa only [ages,List.map_map,show Prod.fst ∘ rev = (Prod.fst:Tagged ι → ℕ) from rfl,
      List.map_reverse,List.count_reverse] using hw.limit i
  · intro e he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    exact h _ _ (hw.source z (List.mem_reverse.mp hz))
  · simp only [elements,List.prod_inv_reverse,List.map_reverse,List.map_map,rev,Function.comp_def]

namespace Motion
variable (h : Motion f V)
include h

lemma age_sum (u : Aged V ν A l) :
    total 1 (elements l) ≤ (A:ℝ)*(1*exp (-(1/3)*f.clock.first ν))*(1-exp (-(1/3)))⁻¹ := by
  apply u.budget f.clock (by norm_num) zero_le_one
  intro i g hg
  rw [one_mul,←f.time]
  exact (h.low _ _ hg).trans_eq (by ring_nf)

theorem low_actor (hd : 0<δ) (hb : Budget A δ (f.clock.first ν))
    {g : Lifts ι} (u : Actor V ν A g) : torusGauge g 1 ≤ δ := by
  obtain ⟨w,hw,rfl⟩ := u
  have he := (first_product _).trans (exp_le_exp.mpr ((h.age_sum hw).trans hb))
  rw [exp_log (by positivity)] at he
  linarith

theorem high_actor (A r : ℕ) :
    ∃ K : ℝ, 1≤K ∧ ∀ ν, ∀ g : Lifts ι, Actor V ν A g → torusGauge g r ≤ K := by
  obtain ⟨C,hC,e⟩ := h.uniform r
  let d := (1:ℝ)/10
  have hd : 0<d := by unfold d;positivity
  let B := (A:ℝ)*(C*1)*(1-exp (-d))⁻¹
  obtain ⟨K,hK,hb⟩ := finite_sum_cost ι r B
  refine ⟨K,hK,fun ν g hg => ?_⟩
  obtain ⟨w,hw,rfl⟩ := hg
  apply hb
  have hh : total r (elements w) ≤
      (A:ℝ)*(C*exp (-d*f.clock.first ν))*(1-exp (-d))⁻¹ := by
    apply hw.budget f.clock hd (zero_le_one.trans hC)
    intro i v hv;rw [←f.time];exact e _ _ hv
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _
    (inv_nonneg.mpr (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hd.le))))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
      (zero_le_one.trans (f.clock.unit ν)))) (zero_le_one.trans hC)) (Nat.cast_nonneg _)

theorem actor_cost {a : ThinArray.Weight I} (w : ThinArray.Witness a)
    {ν : I → J} {g : I → Lifts ι} (u : ∀ i, Actor V (ν i) A (g i)) :
    ThinArray.CostField w (fun i => displacement (g i)) := by
  refine ⟨fun _ => (regular _).smooth,fun r => ?_⟩
  obtain ⟨C,hC,e⟩ := h.high_actor A r
  exact ⟨_,Rapid.Moderate.const w.val (zero_le_one.trans hC),
    fun i => (Tame.size _ _).mono le_rfl (e _ _ (u i))⟩

end Motion
end HaefligerThurston.Fourier.Tower
