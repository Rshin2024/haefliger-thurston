import CellsRotationDisk

/-! A radial family of genuine rotations whose first column sweeps the sphere once. -/
noncomputable section
namespace HaefligerThurston.Cells

namespace Rotation
variable {k : ℕ}

/-- A unit vector with first coordinate −1 has zero tail, and the pole of
the parameter disk gives an explicit representative on its boundary. -/
lemma south (y : Column (k+1+1)) (hy : UnitCol y) (h : y 0 = -1) :
    ∃ t, column (family k t) = y := by
  rw [UnitCol, Fin.sum_univ_succ, h] at hy
  have hz : ∑ i : Fin (k+1), y i.succ ^ 2 = 0 := by linarith
  have ht := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => sq_nonneg (y i.succ))).mp hz
  obtain ⟨t,he⟩ := coords_range (pole k) (pole_unit k).le
  have hb : ‖t.val‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← coords_sq, he]
    exact pole_unit k
  refine ⟨t, (side t hb).trans ?_⟩
  funext i
  cases i using Fin.cases with
  | zero => simp [pole, h]
  | succ j => simp [pole, sq_eq_zero_iff.mp (ht j (Finset.mem_univ _))]

/-- Away from the south pole the nonnegative hemisphere height is
`a = √((1 + y₀)/2)`. The remaining coordinates are the tail divided by `2a`. -/
lemma onto (y : Column (k+1+1)) (hy : UnitCol y) :
    ∃ t, column (family k t) = y := by
  by_cases h : y 0 = -1
  · exact south y hy h
  rw [UnitCol, Fin.sum_univ_succ] at hy
  have ht : 0 ≤ ∑ i : Fin (k+1), y i.succ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl : -1 < y 0 := lt_of_le_of_ne (by nlinarith) (Ne.symm h)
  let a := Real.sqrt ((1 + y 0) / 2)
  have hp : 0 < (1 + y 0) / 2 := by linarith
  have ha : 0 < a := Real.sqrt_pos.mpr hp
  have ha₂ : a ^ 2 = (1 + y 0) / 2 := Real.sq_sqrt hp.le
  have hd : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha.ne'
  let x : Column (k+1) := fun i => y i.succ / (2 * a)
  have hx : ∑ i, x i ^ 2 = 1 - a ^ 2 := by
    simp only [x, div_pow, ← Finset.sum_div]
    apply (div_eq_iff (pow_ne_zero _ hd)).mpr
    rw [mul_pow, ha₂]
    nlinarith
  obtain ⟨t,he⟩ := coords_range x (hx.le.trans (sub_le_self _ (sq_nonneg a)))
  have hh : height t = a := by
    rw [← sq_eq_sq₀ (height_nonneg t) ha.le, height_sq, ← coords_sq, he, hx]
    ring
  refine ⟨t, ?_⟩
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [column_zero, hh, ha₂]
    ring
  | succ j =>
    rw [column_succ, hh, he]
    exact mul_div_cancel₀ _ hd

end Rotation

/-- The parameter cell is identified along its boundary by the first column
alone. The full rotation remains continuous there and may vary on that boundary. -/
theorem radial_rotations (n : ℕ) (hn : 0 < n) :
    ∃ A : C(Cell n, SO (n+1)),
      (∀ y : Column (n+1), UnitCol y → ∃ t, column (A t) = y) ∧
      (∀ t u, column (A t) = column (A u) → t = u ∨ (‖t.val‖ = 1 ∧ ‖u.val‖ = 1)) ∧
      ∀ t : Cell n, ‖t.val‖ = 1 → column (A t) = -pole n := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k => exact ⟨Rotation.family k, Rotation.onto, Rotation.same, Rotation.side⟩

end HaefligerThurston.Cells
