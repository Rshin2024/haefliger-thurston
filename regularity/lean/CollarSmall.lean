import CollarUnit

/-! A single smallness condition for the normalized input. -/

noncomputable section
namespace HaefligerThurston.Collar.Sobolev
open MeasureTheory Metric Set Rapid
open HaefligerThurston.Factor.Coordinates HaefligerThurston.Factor.Geometry
open HaefligerThurston.Factor.Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I))
  {n m : ℕ} {f : Space I → Space I} {g h : Diff (Space I)} {M : ℝ}


namespace UnitEstimate
variable {μ} {J : ℕ} (P : UnitEstimate μ J) {d : ℝ}

def low := P.s + 3
def threshold := min P.c (epsilon I / P.price 3) / 3^P.low
def limit := min P.star (min (P.cut 3) (min 1 (epsilon I / P.price 3)))

lemma threshold_pos : 0 < P.threshold := by
  have hp := epsilon_pos I
  have h := (P.pos.2.2 3).2
  exact div_pos (lt_min P.pos.1 (by positivity)) (by positivity)

lemma limit_pos : 0 < P.limit := by
  have hp := epsilon_pos I
  obtain ⟨hk,hl⟩ := P.pos.2.2 3
  exact lt_min P.pos.2.1 (lt_min hk (lt_min zero_lt_one (by positivity)))

lemma limit_le : P.limit ≤ 1 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

lemma small (r : Radius) (h : gauge g P.low ≤ P.threshold*d^17)
    {i : ℕ} (hi : i ≤ P.low) :
    gauge (shrink _ r g) i ≤ min P.c (epsilon I/P.price 3) * d^17 := by
  apply (Rapid.gauge_mono _ hi).trans
  apply (shrink_gauge r g _).trans
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (3:ℝ)^P.low)).trans
  exact le_of_eq (by unfold threshold;field_simp)

def Controls (P : UnitEstimate μ J) (r : Radius) (g : Diff (Space I)) (d : ℝ)
    (z : Diff (Space I) × Diff (Space I)) :=
  Inside z.1.val 3 ∧ Inside z.2.val 3 ∧
  gauge z.1 3 ≤ epsilon I ∧ gauge z.2 3 ≤ epsilon I ∧
  ∀ n, d ≤ P.cut n →
    gauge z.1 n ≤ P.price n*d ∧
    gauge z.2 n ≤ P.price n*gauge (shrink _ r g) (P.s+n)/d^8 ∧
    H μ (P.s+n) z.1 ≤ P.price n*d ∧
    H μ (P.s+n) z.2 ≤ P.price n*H μ (P.s+n) (shrink _ r g)/d^8

theorem prepare (r : Radius) (hg : Inside g.val r.val) (hd : 0 < d)
    (hu : d ≤ P.limit) (h : gauge g P.low ≤ P.threshold*d^17) :
    ∃ w : Summation.Word (Diff (Space I)), w.length ≤ J ∧ Summation.val w = shrink _ r g ∧
      ∀ z ∈ w, P.Controls r g d z := by
  rw [limit,le_min_iff,le_min_iff,le_min_iff] at hu
  have h₀ := P.small r h (show P.s ≤ P.low by unfold low; omega)
  have h₁ := P.small r h (i:=P.s+3) le_rfl
  have hsmall := h₀.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hd.le _))
  obtain ⟨w,l,v,e⟩ := P.factor _ (shrink_inside r hg) d hd hu.1 hsmall
  refine ⟨w,l,v,?_⟩
  intro z hz
  obtain ⟨a,b,f⟩ := e z hz
  obtain ⟨i,j,_⟩ := f 3 hu.2.1
  have hc := (P.pos.2.2 3).2
  refine ⟨a,b,?_,?_,f⟩
  · exact i.trans (by rw [mul_comm]; exact (le_div_iff₀ hc).mp hu.2.2.2)
  · have hb := h₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hd.le _))
    apply j.trans
    rw [div_le_iff₀ (by positivity : 0 < d^8)]
    apply (mul_le_mul_of_nonneg_left hb hc.le).trans
    rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hu.2.2.1 (by decide))
      (epsilon_pos _).le

end UnitEstimate
end HaefligerThurston.Collar.Sobolev
