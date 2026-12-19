import FactorRealBase

/-!
# Uniform sharp and tame estimates for the actual fragmented expansion

No transported-jet hypotheses remain. The starting budget and the
first-derivative threshold are fixed independently of the order.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set Metric Coordinates
open scoped ContDiff

lemma expansion_mono {n r : ℕ} {C D δ : ℝ} (hc : 0 ≤ C) (h : C ≤ D) (hd : 0 ≤ δ) :
    expansion n r C δ ≤ expansion n r D δ := by
  have hd' := hc.trans h
  unfold expansion
  gcongr

lemma expansion_ceiling (n r : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ ∈ Icc (0:ℝ) 1, expansion n r C δ ≤ A := by
  let A := 2 * (1+C)^r * Real.sqrt ((1+C) * ((2:ℝ)^n * (1+C)) * (1+C))
  refine ⟨A,by unfold A; positivity,?_⟩
  intro δ hδ
  have hd := hδ.1
  have hu := hδ.2
  have h₁ : 1+δ ≤ 2 := by linarith
  have h₂ : 1+C*δ^2 ≤ 1+C :=
    add_le_add le_rfl (mul_le_of_le_one_right hc (pow_le_one₀ hd hu))
  have h₃ : 1+C*δ ≤ 1+C := add_le_add le_rfl (mul_le_of_le_one_right hc hu)
  have h₄ : (1+C*δ^2)/(1+δ) ≤ 1+C :=
    (div_le_self (by positivity) (le_add_of_nonneg_right hd)).trans h₂
  unfold expansion A
  gcongr

namespace Geometry.Data

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {a : Atlas (Space I)} {δ η ε : ℝ} {g : Space I → Space I}

def output (b : Data a δ η ε g) : Space I → Space I := ⇑(b.Φ a.m) - id

omit [Nonempty I] [DecidableEq I] in
lemma output_smooth (b : Data a δ η ε g) : ContDiff ℝ ∞ b.output :=
  (b.product_smooth _).1.sub contDiff_id

omit [Nonempty I] [DecidableEq I] in
lemma output_vanishes (b : Data a δ η ε g) (x : Space I)
    (hx : x ∉ closedBall (0:Space I) 1) : b.output x = 0 := by
  rw [mem_closedBall_zero_iff] at hx
  exact sub_eq_zero.mpr (b.product_support _ _ (by linarith [b.δpos]))

omit [Nonempty I] [DecidableEq I] in
lemma output_compact (b : Data a δ η ε g) : HasCompactSupport b.output :=
  HasCompactSupport.intro (isCompact_closedBall ..) b.output_vanishes

omit [Nonempty I] [μ.IsAddHaarMeasure] in
lemma budget_bottom (g : Space I → Space I) :
    budget μ (bottom I) g = total μ (2*bottom I) g := by
  rw [budget,max_eq_right (by omega)]

/-- The sharp coefficient has one constant for all orders. The lower
term is the sum of input homogeneous norms only through r−1. -/
theorem real_expansion (a : Atlas (Space I)) :
    ∃ L C : ℝ, 1 ≤ L ∧ 0 ≤ C ∧ ∀ r : ℕ, 2*bottom I < r → ∃ D : ℝ, 0 ≤ D ∧
      ∀ {δ η ε : ℝ} {g : Space I → Space I} (b : Data a δ η ε g),
        L * total μ (2*bottom I) g ≤ 1 → ε ≤ δ^2 →
        orderNorm μ r b.output ≤
          expansion (Module.finrank ℝ (Space I)) r C δ * orderNorm μ r g +
          D * total μ (r-1) g ∧
        total μ r b.output ≤ D * total μ r g := by
  obtain ⟨L,hL,hl⟩ := real_low μ a
  obtain ⟨C,hC,hc⟩ := uniform_expansion μ a a.domain_compact a.outerDomain_compact
    a.speed_ge a.volumeCost_ge (zero_le_one.trans hL) (K₀:=1) zero_le_one
  refine ⟨L,C,hL,hC,?_⟩
  intro r hr
  let n := Module.finrank ℝ (Space I)
  obtain ⟨D,hD,hd⟩ := hc r (by omega)
  obtain ⟨A,hA,ha⟩ := expansion_ceiling n r hC
  obtain ⟨P,hP,hp⟩ := total_to_order μ (isCompact_closedBall (0:Space I) 1) (Subset.refl _) r
  have hP' := zero_le_one.trans hP
  refine ⟨max D (P*(A+D)),hD.trans (le_max_left _ _),?_⟩
  intro δ η ε g b hsmall he
  have hδ := b.δpos
  have hδ' : δ ≤ 1 := by linarith [b.δsmall]
  have he' : ε ≤ 1/4 := he.trans (by nlinarith [b.δsmall])
  rw [← budget_bottom] at hsmall
  obtain ⟨z⟩ := hl b he' hsmall
  have hh := hd b z (by simpa using he)
  rw [budget,max_eq_left (by omega : 2*bottom I ≤ r-1)] at hh
  constructor
  · exact hh.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (total_nn ..)))
  · apply (hp b.output b.output_smooth b.output_vanishes).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (total_nn ..))
    rw [mul_assoc,add_mul]
    apply mul_le_mul_of_nonneg_left _ hP'
    exact hh.trans (add_le_add
      (mul_le_mul (ha δ ⟨hδ.le,hδ'⟩) (order_le_total μ le_rfl g) (order_nn ..) hA)
      (mul_le_mul_of_nonneg_left (total_mono μ (by omega) g) hD))

end Geometry.Data
end HaefligerThurston.Factor
