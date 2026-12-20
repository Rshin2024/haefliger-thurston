import Disproof.AProjection

/-! Represent pairings against a second orthogonal family in the first closed span. -/
noncomputable section
namespace HTFamily.A
open HTNegative.A

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The closed linear span of the given family. -/
def cyc (P : ι → H) : Submodule ℝ H :=
  (Submodule.span ℝ (Set.range P)).topologicalClosure

theorem cyc_gen (P : ι → H) (j : ι) : P j ∈ cyc P :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self j))

variable [CompleteSpace H]

theorem cyc_ext (P : ι → H) {x y : H} (hx : x ∈ cyc P) (hy : y ∈ cyc P)
    (h : ∀ j, inner ℝ x (P j) = inner ℝ y (P j)) : x = y := by
  have hz : proj P (x - y) = 0 := by
    apply proj_zero
    intro j
    rw [inner_sub_left, h j, sub_self]
  rwa [map_sub, proj_fix P x hx, proj_fix P y hy, sub_eq_zero] at hz

theorem represent_self (P : ι → H) (x : H) :
    ∃ y : H, y ∈ cyc P ∧ ∀ j, inner ℝ y (P j) = inner ℝ x (P j) := by
  refine ⟨proj P x, proj_mem P x, ?_⟩
  intro j
  rw [proj_self, proj_gen]

/-- Reflection in the span of the diagonal vectors sends each first-family
generator to its partner. Project the reflected vector back into the first span. -/
theorem represent (P Q : ι → H)
    (h : ∀ j k, inner ℝ (P j) (P k) = inner ℝ (Q j) (Q k))
    (hp : ∀ j k, inner ℝ (P j) (Q k) = 0) (x : H) :
    ∃ y : H, y ∈ cyc P ∧ ∀ j, inner ℝ y (P j) = inner ℝ x (Q j) := by
  let D : ι → H := fun j => P j + Q j
  obtain ⟨y, hy, he⟩ := represent_self P (proj D x + proj D x - x)
  refine ⟨y, hy, ?_⟩
  intro j
  have hdiff : proj D (P j - Q j) = 0 := by
    apply proj_zero
    intro k
    have hqp : inner ℝ (Q j) (P k) = 0 := by rw [real_inner_comm, hp]
    change inner ℝ (P j - Q j) (P k + Q k) = 0
    rw [inner_sub_left, inner_add_right, inner_add_right, hp, hqp, h, add_zero,
      zero_add, sub_self]
  rw [map_sub, sub_eq_zero] at hdiff
  have hsum : proj D (P j) + proj D (P j) = P j + Q j := by
    rw [show proj D (P j) + proj D (P j) = proj D (P j) + proj D (Q j)
      from congrArg (proj D (P j) + ·) hdiff, ← map_add]
    exact proj_gen D j
  rw [he, inner_sub_left, inner_add_left, proj_self, ← inner_add_right, hsum,
    inner_add_right, add_sub_cancel_left]

end HTFamily.A
