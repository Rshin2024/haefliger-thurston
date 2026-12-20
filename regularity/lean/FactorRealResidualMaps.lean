import FactorRealApprox

/-!
# The actual residual G = R⁻¹H and its elementary estimates

Only the low-frequency product R and its estimates are supplied.
H is constructed using the perturbation theorem.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff NNReal

variable {I : Type} [Fintype I] [DecidableEq I] {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {s : ℕ} {L : ℕ → ℝ} {δ β : ℝ} {h : Jet I}

namespace Input

variable {z : Input μ s L}

lemma guard_upper (z : Input μ s L) {R : ℝ}
    (hR : R = z.P 0 ∨ R = L 0 ∨ R = z.c.K s*L 0 ∨ R = z.Z 0) :
    z.c.W * R ≤ z.guard := by
  have a := z.hP 0
  have b := z.hL 0
  have c := z.Z_one 0
  have d := mul_nonneg (zero_le_one.trans (z.c.hK s)) (zero_le_one.trans b)
  apply le_trans _ (le_add_of_nonneg_left (zero_le_one.trans z.hsrc))
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans z.c.hW)
  rcases hR with rfl|rfl|rfl|rfl <;> linarith

namespace Small

variable (H : z.Small δ β)

include H

lemma pow4 : δ^4 ≤ 1/2 := by
  have hd : δ ≤ 1 := H.upper.trans (by norm_num)
  exact (pow_le_pow_of_le_one H.pos.le hd (by decide : 1 ≤ 4)).trans
    ((pow_one _).le.trans H.upper)

lemma input_cap (hh : h ∈ onBall μ s β) : z.guard * q μ s 0 h ≤ δ^4 :=
  (mul_le_mul_of_nonneg_left (show q μ s 0 h ≤ β from hh)
    (zero_le_one.trans z.guard_one)).trans H.cap

lemma weighted_cap (hh : h ∈ onBall μ s β) {R V : ℝ}
    (hR : R = z.P 0 ∨ R = L 0 ∨ R = z.c.K s*L 0 ∨ R = z.Z 0)
    (hV : V ≤ R * q μ s 0 h) : z.c.W * V ≤ δ^4 := by
  apply (mul_le_mul_of_nonneg_left hV (zero_le_one.trans z.c.hW)).trans
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (z.guard_upper hR) (apply_nonneg _ _)).trans (H.input_cap hh)

lemma source_valid [Nonempty I] (hh : h ∈ onBall μ s β) :
    displacement (source h) = field h := by
  have he : z.src ≤ z.guard := by
    unfold guard
    apply le_add_of_nonneg_right
    apply mul_nonneg (zero_le_one.trans z.c.hW)
    linarith only [z.hP 0,z.hL 0,z.Z_one 0,
      mul_nonneg (zero_le_one.trans (z.c.hK s)) (zero_le_one.trans (z.hL 0))]
  exact source_eq h fun x => (z.slope h x).trans
    ((mul_le_mul_of_nonneg_right he (apply_nonneg _ _)).trans ((H.input_cap hh).trans H.pow4))

lemma source_tight [Nonempty I] (hh : h ∈ onBall μ s β) : Tight (source h) := by
  rw [Tight,H.source_valid hh]
  exact (field_unit h).two

lemma source_high [Nonempty I] (hh : h ∈ onBall μ s β) (i : ℕ) :
    mass μ (s+i) (source h) ≤ z.P i * q μ s i h := by
  rw [mass,H.source_valid hh]
  exact z.major i h

lemma source_cap [Nonempty I] (hh : h ∈ onBall μ s β) :
    z.c.W * mass μ (core I) (source h) ≤ δ^4 :=
  H.weighted_cap hh (Or.inl rfl) ((mass_mono μ (by have := z.high; omega) _).trans
    (H.source_high hh 0))

end Small
end Input

namespace Approx
variable (w : Approx μ s δ β L)
def R (h : Jet I) := word (w.raw h)
def G (h : Jet I) := (w.R h)⁻¹ * source h

def residual (h : Jet I) : Space I → Space I := by
  classical
  exact if h ∈ onBall μ s β then displacement (w.G h) else 0

lemma residual_on (hh : h ∈ onBall μ s β) : w.residual h = displacement (w.G h) := by
  classical
  simp only [residual,ite_eq_left hh]

lemma residual_off (hh : β < q μ s 0 h) : w.residual h = 0 := by
  classical
  simp only [residual,ite_eq_right (show h ∉ onBall μ s β from not_le.mpr hh)]

lemma residual_smooth (h : Jet I) : ContDiff ℝ ∞ (w.residual h) := by
  rcases le_or_gt (q μ s 0 h) β with hh|hh
  · rw [w.residual_on hh]; exact displacement_smooth _
  · rw [w.residual_off hh]; exact contDiff_const

lemma G_action (h : Jet I) (x : Space I) : w.R h • w.G h • x = source h • x := by
  rw [G,mul_smul,smul_inv_smul]

end Approx

namespace Input.Small
variable {z : Input μ s L} (H : z.Small δ β) (w : Approx μ s δ β L)
include H

lemma raw_tight (hh : h ∈ onBall μ s β) : Tight (w.R h) := by
  intro x hx
  exact sub_eq_zero.mpr (w.inside h hh x (by linarith [H.upper]))

lemma raw_cap (hh : h ∈ onBall μ s β) : z.c.W * mass μ (core I) (w.R h) ≤ δ^4 :=
  H.weighted_cap hh (Or.inr (Or.inl rfl)) ((mass_mono μ (by have := z.high; omega) _).trans
    (w.high 0 h hh))

lemma raw_inverse (hh : h ∈ onBall μ s β) (i : ℕ) :
    mass μ (s+i) (w.R h)⁻¹ ≤ z.c.K (s+i) * L i * q μ s i h := by
  rw [mul_assoc]
  exact (z.c.inv _ (by have := z.high; omega) _ (H.raw_tight w hh)
    ((H.raw_cap w hh).trans (H.pow4.trans (by norm_num)))).trans
      (mul_le_mul_of_nonneg_left (w.high i h hh) (zero_le_one.trans (z.c.hK _)))

lemma raw_inverse_cap (hh : h ∈ onBall μ s β) :
    z.c.W * mass μ (core I) (w.R h)⁻¹ ≤ δ^4 :=
  H.weighted_cap hh (R:=z.c.K s*L 0) (Or.inr (Or.inr (Or.inl rfl)))
    ((mass_mono μ (by have := z.high; omega) _).trans (H.raw_inverse w hh 0))

variable [Nonempty I]

lemma G_tight (hh : h ∈ onBall μ s β) : Tight (w.G h) :=
  (H.raw_tight w hh).inv.mul (H.source_tight hh)

lemma G_order (hh : h ∈ onBall μ s β) (i : ℕ) :
    mass μ (s+i) (w.G h) ≤ z.Z i * q μ s i h := by
  have h₁ := H.pow4.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  apply (z.c.mul _ (by have := z.high; omega) _ _ (H.raw_tight w hh).inv (H.source_tight hh)
    ((H.raw_inverse_cap w hh).trans h₁) ((H.source_cap hh).trans h₁)).trans
  rw [Input.Z,mul_assoc (z.c.K (s+i)),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (H.raw_inverse w hh i) (H.source_high hh i))
    (zero_le_one.trans (z.c.hK _))

lemma G_cap (hh : h ∈ onBall μ s β) : z.c.W * mass μ (core I) (w.G h) ≤ δ^4 :=
  H.weighted_cap hh (Or.inr (Or.inr (Or.inr rfl))) ((mass_mono μ
    (by have := z.high; omega) _).trans (H.G_order w hh 0))

lemma equation (hh : h ∈ onBall μ s β) (x : Space I) :
    x + field h x = word (w.raw h) • (x + w.residual h x) := by
  rw [w.residual_on hh,← H.source_valid hh,← smul_eq,← smul_eq]
  exact (w.G_action h x).symm

lemma residual_support (v : Jet I) (x : Space I) (hx : 1+δ/8 < ‖x‖) :
    w.residual v x = 0 := by
  rcases le_or_gt (q μ s 0 v) β with hv|hv
  · have hh := H.equation w hv x
    rw [field_unit v _ (by linarith [H.pos]),add_zero] at hh
    have he : x+w.residual v x = x :=
      MulAction.injective (word (w.raw v)) (hh.symm.trans (w.inside v hv x hx).symm)
    exact add_left_cancel (he.trans (add_zero x).symm)
  · rw [w.residual_off hv,Pi.zero_apply]

end Input.Small
end HaefligerThurston.Factor.Concrete
