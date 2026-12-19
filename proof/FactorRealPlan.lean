import FactorRealStack

/-!
# Uniform scales and derivative bounds for an Euler frame

All costs are chosen before the scalar δ, the smoothed field and
the source. A single threshold makes all signed partial products valid.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I] (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {m : ℕ} (F : Frame I m) (s : ℕ)

structure Plan where
  c : Calculus μ
  high : core I < s
  U : ℝ
  hU : 1 ≤ U
  low : LowSource μ U
  C : ℕ → ℝ
  pass : ∀ N : ℝ, 0 < N → Nonempty (Smoothing μ N C)
  D : ℕ → ℝ
  hD : ∀ i, 1 ≤ D i
  initial : ∀ i (h : Jet I), q μ s 0 h ≤ D i * q μ s i h
  first : ∀ i l, total μ (s+i+1) (F.motion l).first ≤ D i
  second : ∀ i (j : ℕ), j ≤ 3 → ∀ {δ : ℝ}, Range δ → ∀ p : Smoothing μ (freq δ) C,
    ∀ h : Jet I, ∀ l : Fin m,
      total μ (s+i+j) (F.second l (p.p h)) ≤ D i * freq δ ^ j * q μ s i h
  smoothed : ∀ i (j : ℕ), j ≤ 1 → ∀ {δ : ℝ}, Range δ → ∀ p : Smoothing μ (freq δ) C,
    ∀ h : Jet I, orderNorm μ (s+i+j) (p.p h) ≤ D i * freq δ ^ j * q μ s i h

theorem plan_exists [Nonempty I] (hs : core I < s) : Nonempty (Plan μ F s) := by
  obtain ⟨c⟩ := calculus_exists μ
  obtain ⟨U,hU,hu⟩ := low_source μ
  obtain ⟨C,hC,hc⟩ := smoothing_exists μ
  obtain ⟨E,hE⟩ := Finite.exists_le (fun k : Fin 2 => C k)
  have costs (i : ℕ) :
      ∃ D : ℝ, 1 ≤ D ∧ E ≤ D ∧ (∀ h : Jet I, q μ s 0 h ≤ D * q μ s i h) ∧
      (∀ l : Fin m, total μ (s+i+1) (F.motion l).first ≤ D) ∧
      ∀ j : ℕ, j ≤ 3 → ∀ {δ : ℝ}, Range δ → ∀ p : Smoothing μ (freq δ) C,
        ∀ h : Jet I, ∀ l : Fin m,
        total μ (s+i+j) (F.second l (p.p h)) ≤ D * freq δ ^ j * q μ s i h := by
    obtain ⟨P,hP,hp⟩ := total_to_order μ (isCompact_closedBall (0:Space I) 1) subset_rfl (s+i)
    obtain ⟨A,hA⟩ := Finite.exists_le (fun l : Fin m => total μ (s+i+1) (F.motion l).first)
    choose B _ hb using fun j => F.second_total μ s i j hC
    obtain ⟨G,hG⟩ := Finite.exists_le (fun j : Fin 4 => B j)
    let D := max P (max E (max A G))
    have h₁ : P ≤ D := le_max_left _ _
    have h₂ : E ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    have h₃ : A ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h₄ : G ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨D,hP.trans h₁,h₂,?_,fun l => (hA l).trans h₃,?_⟩
    · intro v
      apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (apply_nonneg _ _))
      rw [q_eq,q_eq]
      exact (order_le_total μ (by omega : s+0 ≤ s+i) _).trans
        (hp _ (field_smooth v) (field_unit v).support)
    · intro j hj δ hd p v l
      exact (hb j hd p v l).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hG ⟨j,by omega⟩).trans h₄)
          (pow_nonneg hd.freq_pos.le _)) (apply_nonneg _ _))
  choose D hd he hi hf hh using costs
  refine ⟨⟨c,hs,U,hU,hu,C,hc,D,hd,hi,hf,hh,?_⟩⟩
  intro i j hj δ hδ p v
  rw [q_eq]
  exact (p.gain v (s+i) j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((hE ⟨j,by omega⟩).trans (he i))
      (pow_nonneg hδ.freq_pos.le _)) (order_nn ..))

variable {μ F s} {δ : ℝ}

namespace Plan
variable (z : Plan μ F s)

def smallCost := z.c.W * (z.c.price (core I) m * z.D 0)
def finiteCost := z.U * (Motion.fullCost I (2*bottom I) * z.D 0)

lemma smallCost_pos : 0 < z.smallCost :=
  mul_pos z.c.w_pos (mul_pos (zero_lt_one.trans_le (z.c.price_one _ _))
    (zero_lt_one.trans_le (z.hD _)))

lemma finiteCost_nn : 0 ≤ z.finiteCost :=
  mul_nonneg (zero_le_one.trans z.hU)
    (mul_nonneg (Motion.fullCost_nn _) (zero_le_one.trans (z.hD _)))

structure Small (δ : ℝ) : Prop extends Range δ where
  inputs : z.U * (z.D 0 * time δ) ≤ 1/8
  products : z.smallCost * time δ ≤ 1

lemma admissible :
    ∃ d : ℝ, 0 < d ∧ ∀ δ, 0 < δ → δ ≤ d → z.Small δ := by
  have hu := zero_lt_one.trans_le z.hU
  have hd := zero_lt_one.trans_le (z.hD 0)
  have hp := z.smallCost_pos
  let a := (1/8) / (z.U*z.D 0)
  let b := 1/z.smallCost
  refine ⟨min (1/64) (min a b),lt_min (by norm_num)
    (lt_min (by unfold a; positivity) (by unfold b; positivity)),?_⟩
  intro δ hδ hh
  have h : Range δ := ⟨hδ,hh.trans (min_le_left _ _)⟩
  have ha : time δ ≤ a := h.tle.trans (hh.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hb : time δ ≤ b := h.tle.trans (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨h,?_,?_⟩
  · rw [← mul_assoc,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < z.U*z.D 0)).mp ha
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp hb

lemma field_low {f : Space I → Space I} (hf : ContDiff ℝ ∞ f) (hs : WithinTwo f) :
    LowSize f (z.U * total μ (2*bottom I) f) := by
  constructor
  · intro x
    simpa only [norm_iteratedFDeriv_zero] using (z.low.top hf hs 0 (Nat.zero_le _) x)
  · exact z.low.deriv hf hs
  · exact z.low _ hf hs 2 (by unfold bottom; omega)

end Plan
end HaefligerThurston.Factor.Concrete
