import FiniteCritical.HurBox
import Family.MHalfBox

/-! Concatenation along the final coordinate of the stick-breaking cube. -/
noncomputable section
namespace HTFamily.M
open FiniteOrderTools.Hur

private lemma trans_lower {Y : Type} [TopologicalSpace Y] {y : Y} {k : ℕ}
    (a b : GenLoop (Fin k) Y y) (i : Fin k) (u : B k) (s : unitInterval)
    (hs : s.val = (u i).val / 2) :
    GenLoop.transAt i a b (Function.update u i s) = a u := by
  simp only [GenLoop.transAt, GenLoop.coe_copy, Function.update_self, Function.update_idem, hs]
  have h : (u i).val / 2 ≤ 1 / 2 := (div_le_div_iff_of_pos_right zero_lt_two).mpr
    (u i).property.2
  rw [ite_eq_left h, mul_div_cancel₀ _ two_ne_zero, Set.projIcc_val, Function.update_eq_self]

private lemma trans_upper {Y : Type} [TopologicalSpace Y] {y : Y} {k : ℕ}
    (a b : GenLoop (Fin k) Y y) (i : Fin k) (u : B k) (s : unitInterval)
    (hs : s.val = ((u i).val + 1) / 2) :
    GenLoop.transAt i a b (Function.update u i s) = b u := by
  simp only [GenLoop.transAt, GenLoop.coe_copy, Function.update_self, Function.update_idem, hs]
  split
  · -- At the midpoint the first loop ends and the second loop starts at y.
    next h =>
      have h₀ : (u i).val = 0 := le_antisymm
        (add_le_iff_nonpos_left.mp ((div_le_div_iff_of_pos_right zero_lt_two).mp h))
        (u i).property.1
      refine (GenLoop.boundary a _ ⟨i, Or.inr ?_⟩).trans
        (GenLoop.boundary b _ ⟨i, Or.inl (Subtype.ext h₀)⟩).symm
      rw [Function.update_self, h₀, zero_add, mul_div_cancel₀ _ two_ne_zero]
      exact Set.projIcc_val zero_le_one (1 : unitInterval)
  · rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right, Set.projIcc_val,
      Function.update_eq_self]

/-- The simplex representing a concatenation restricts to the two given
based simplices under bisection of the last edge. -/
theorem loop_halves {Y : Type} [TopologicalSpace Y] {y : Y} {k : ℕ}
    {a b : C(S (k+1),Y)} (ha : Based y a) (hb : Based y b) :
    ∃ (f : C(S (k+1),Y)) (hf : Based y f),
      loop hf = GenLoop.transAt (Fin.last k) (loop ha) (loop hb) ∧
      (∀ x, f (lower k x) = a x) ∧ (∀ x, f (upper k x) = b x) := by
  obtain ⟨f, hf, he⟩ := present (GenLoop.transAt (Fin.last k) (loop ha) (loop hb))
  refine ⟨f, hf, he, ?_, ?_⟩
  · intro x
    obtain ⟨u, rfl⟩ := box_surjective (k+1) x
    rw [box_lower, ← loop_apply hf, he, ← loop_apply ha]
    exact trans_lower _ _ _ _ _ (half₀_val _)
  · intro x
    obtain ⟨u, rfl⟩ := box_surjective (k+1) x
    rw [box_upper, ← loop_apply hf, he, ← loop_apply hb]
    exact trans_upper _ _ _ _ _ (half₁_val _)

end HTFamily.M
