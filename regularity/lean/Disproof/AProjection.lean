import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Orthogonal projection onto the closed span of a family in a real Hilbert space. -/
noncomputable section
namespace HTNegative.A

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type}

/-- Orthogonal projection onto the closed linear span of the given vectors. -/
def proj (a : ι → H) : H →L[ℝ] H :=
  (Submodule.span ℝ (Set.range a)).topologicalClosure.starProjection

theorem proj_self (a : ι → H) (x y : H) :
    inner ℝ (proj a x) y = inner ℝ x (proj a y) :=
  (Submodule.span ℝ (Set.range a)).topologicalClosure.inner_starProjection_left_eq_right x y

theorem proj_mem (a : ι → H) (x : H) :
    proj a x ∈ (Submodule.span ℝ (Set.range a)).topologicalClosure :=
  (Submodule.span ℝ (Set.range a)).topologicalClosure.starProjection_apply_mem x

theorem proj_fix (a : ι → H) (x : H)
    (hx : x ∈ (Submodule.span ℝ (Set.range a)).topologicalClosure) : proj a x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

theorem proj_gen (a : ι → H) (i : ι) : proj a (a i) = a i :=
  proj_fix a _ (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i)))

theorem proj_zero (a : ι → H) (x : H) (hx : ∀ i, inner ℝ x (a i) = 0) :
    proj a x = 0 := by
  rw [proj, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_closure,
    Submodule.mem_orthogonal']
  have h : Submodule.span ℝ (Set.range a) ≤ (innerSL ℝ x).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hx i
  exact fun _ hy => h hy

theorem proj_norm (a : ι → H) (x : H) : ‖proj a x‖ ≤ ‖x‖ :=
  (Submodule.span ℝ (Set.range a)).topologicalClosure.norm_starProjection_apply_le x

end HTNegative.A
