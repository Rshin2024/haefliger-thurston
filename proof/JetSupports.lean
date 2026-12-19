import JetIdeal

/-! A filtration of differential ideals and its canonical extension
to arbitrarily many jet variables. -/
noncomputable section
namespace HaefligerThurston.Jets
open HaefligerThurston.Sharp HaefligerThurston.WeightedCE.Grading MvPolynomial

structure Supports (ι A : Type) [DecidableEq ι] [CommRing A] [Algebra ℚ A] where
  B : Chart ι A
  I : ℝ → Ideal A
  initial : Ideal A
  stable : ∀ s, Stable B (I s)
  test : Stable B initial
  link : ∀ {s t : ℝ}, 0 ≤ s → s < t → Plateau (I s) (I t)
  first : ∀ {s : ℝ}, 0 ≤ s → Plateau initial (I s)
  bump : A
  inside : bump ∈ initial
  nonzero : bump*bump ≠ 0

namespace Supports
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  (D : Supports ι A) (J : Type) {s t : ℝ}

abbrev jet := Jets.chart D.B J
abbrev field (s : ℝ) := fields ι (lifted (D.I s) (Variables ι J))
abbrev testFields := fields ι (lifted D.initial (Variables ι J))

omit [Fintype ι] in
lemma coefficients (s : ℝ) (X : ι → MvPolynomial (Variables ι J) A) :
    X ∈ D.field J s ↔ ∀ i m, coeff m (X i) ∈ D.I s := by
  change (∀ i, X i ∈ Ideal.map C (D.I s)) ↔ _
  simp only [mem_map_C_iff]

def jcollar (hs : 0 ≤ s) (h : s<t) :
    Collar (D.jet J) (D.field J s) (D.field J t) :=
  ((D.link hs h).lift (Variables ι J)).collar
    (lift_stable (D.stable s) J) (lift_stable (D.stable t) J)

def start (hs : 0 ≤ s) :
    Collar (D.jet J) (D.testFields J) (D.field J s) :=
  ((D.first hs).lift (Variables ι J)).collar
    (lift_stable D.test J) (lift_stable (D.stable s) J)

theorem region (s : ℝ) : Region (D.jet J) (D.field J s) :=
  field_region (lift_stable (D.stable s) J)

omit [Fintype ι] in
lemma test_mem (i : ι) :
    axis i (C D.bump) ∈ D.testFields J := by
  intro j
  unfold axis
  split
  · exact Ideal.mem_map_of_mem C D.inside
  · exact (lifted D.initial (Variables ι J)).zero_mem

omit [Fintype ι] in
lemma test_square : (C D.bump : MvPolynomial (Variables ι J) A) * C D.bump ≠ 0 := by
  intro h
  rw [←map_mul] at h
  exact D.nonzero ((C_injective _ _) (h.trans (map_zero _).symm))

def inclusion (hs : 0 ≤ s) (h : s<t) :
    GradedMap (Laurent.grading (D.region J s)) (Laurent.grading (D.region J t)) :=
  Laurent.compare _ _ (D.jcollar J hs h).sub

theorem exact_window [Nontrivial ι] (hs : 0 ≤ s) (h : s<t) {b d M N : ℕ}
    (hd : b ≤ d) (hMN : M ≤ N) :
    transition (D.inclusion J hs h) hd hMN = 0 ↔
      M ≤ d ∨ (2*b ≤ d ∧ M+b ≤ max N (2*d)) := by
  rw [transition_zero]
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  let x := (3*s+t)/4
  let y := (s+t)/2
  let z := (s+3*t)/4
  have hx : s < x := by unfold x;linarith
  have hy : x < y := by unfold x y;linarith
  have hz : y < z := by unfold y z;linarith
  have hz' : z < t := by unfold z;linarith
  exact Laurent.sharp_window (D.start J hs) (D.jcollar J hs hx)
    (D.jcollar J (hs.trans hx.le) hy)
    (D.jcollar J ((hs.trans hx.le).trans hy.le) hz)
    (D.jcollar J (((hs.trans hx.le).trans hy.le).trans hz.le) hz')
    (D.test_mem J i) (D.test_square J) hd hMN

end Supports
end HaefligerThurston.Jets
