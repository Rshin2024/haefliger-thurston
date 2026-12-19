import CellsBasic

/-!
# A product of closed cells in the maximum norm

Concatenating coordinates preserves the maximum of the two radii.
Both index blocks may be empty.
-/
noncomputable section
namespace HaefligerThurston.Cells
open Metric

lemma append_norm {j n : ℕ} (x : Fin j → ℝ) (y : Fin n → ℝ) :
    ‖Fin.append x y‖ = max ‖x‖ ‖y‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans (le_max_left _ _))).mpr ?_
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro k
      rw [Fin.append_left]
      exact (norm_le_pi_norm x k).trans (le_max_left _ _)
    · intro k
      rw [Fin.append_right]
      exact (norm_le_pi_norm y k).trans (le_max_right _ _)
  · refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
    · intro k
      simpa only [Fin.append_left] using norm_le_pi_norm (Fin.append x y) (Fin.castAdd n k)
    · intro k
      simpa only [Fin.append_right] using norm_le_pi_norm (Fin.append x y) (Fin.natAdd j k)

private def block {j n : ℕ} (f : Fin j → Fin n) : C(Cell n,Cell j) :=
  ⟨fun z => ⟨fun k => z.val (f k),mem_closedBall_zero_iff.mpr
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k =>
        (norm_le_pi_norm z.val (f k)).trans (mem_closedBall_zero_iff.mp z.property))⟩,
    by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro k
      exact (continuous_apply (f k)).comp continuous_subtype_val⟩

/-- Cut a cube after the first j coordinates. The inverse uses
`Fin.append`, including when either of the cells is a point. -/
def splitCell (j n : ℕ) : Cell (j+n) ≃ₜ Cell j × Cell n where
  toFun z := (block (Fin.castAdd n) z,block (Fin.natAdd j) z)
  invFun p := ⟨Fin.append p.1.val p.2.val,mem_closedBall_zero_iff.mpr (by
    rw [append_norm]
    exact max_le (mem_closedBall_zero_iff.mp p.1.property)
      (mem_closedBall_zero_iff.mp p.2.property))⟩
  left_inv z := Subtype.ext (Fin.append_castAdd_natAdd (f := z.val))
  right_inv p := Prod.ext (Subtype.ext (funext fun k => Fin.append_left p.1.val p.2.val k))
    (Subtype.ext (funext fun k => Fin.append_right p.1.val p.2.val k))
  continuous_toFun := (block (Fin.castAdd n : Fin j → _)).continuous.prodMk
    (block (Fin.natAdd j : Fin n → _)).continuous
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (Fin.continuous_append (X := ℝ) j n).comp
      (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val)

lemma split_fst (j n : ℕ) (z : Cell (j+n)) (i : Fin j) :
    (splitCell j n z).1.val i = z.val (Fin.castAdd n i) := rfl

lemma split_snd (j n : ℕ) (z : Cell (j+n)) (i : Fin n) :
    (splitCell j n z).2.val i = z.val (Fin.natAdd j i) := rfl

lemma split_symm_val (j n : ℕ) (z : Cell j × Cell n) :
    ((splitCell j n).symm z).val = Fin.append z.1.val z.2.val := rfl

lemma split_norm (j n : ℕ) (z : Cell (j+n)) :
    ‖z.val‖ = max ‖(splitCell j n z).1.val‖ ‖(splitCell j n z).2.val‖ := by
  have h := append_norm (splitCell j n z).1.val (splitCell j n z).2.val
  rwa [← split_symm_val,Homeomorph.symm_apply_apply] at h

lemma split_boundary (j n : ℕ) (z : Cell (j+n)) :
    ‖z.val‖ = 1 ↔ ‖(splitCell j n z).1.val‖ = 1 ∨ ‖(splitCell j n z).2.val‖ = 1 := by
  rw [split_norm]
  have hx := mem_closedBall_zero_iff.mp (splitCell j n z).1.property
  have hy := mem_closedBall_zero_iff.mp (splitCell j n z).2.property
  constructor
  · intro e
    rcases le_total ‖(splitCell j n z).1.val‖ ‖(splitCell j n z).2.val‖ with h | h
    · exact Or.inr ((max_eq_right h).symm.trans e)
    exact Or.inl ((max_eq_left h).symm.trans e)
  · rintro (e|e)
    · rw [e,max_eq_left hy]
    rw [e,max_eq_right hx]

end HaefligerThurston.Cells
