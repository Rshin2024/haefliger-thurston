import CellsOrbit

/-!
# Attaching a product cell to the preceding special orthogonal group

The stabilizer of the first unit vector is the block subgroup diag(1, H).
Consequently each first-column fiber is a left translate of this subgroup.
-/

noncomputable section
namespace HaefligerThurston.Cells

open Matrix
open scoped Matrix
variable {n : ℕ}

namespace Block

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Adjoin a leading row and column with 1 in their common corner. -/
def extend (H : Mat n) : Mat (n + 1) :=
  Matrix.of (Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (H i)))

@[simp] lemma corner (H : Mat n) : extend H 0 0 = 1 := rfl
@[simp] lemma col (H : Mat n) (i : Fin n) : extend H i.succ 0 = 0 := rfl
@[simp] lemma row (H : Mat n) (i : Fin n) : extend H 0 i.succ = 0 := rfl
@[simp] lemma entry (H : Mat n) (i j : Fin n) : extend H i.succ j.succ = H i j := rfl

lemma extend_injective : Function.Injective (extend (n := n)) := by
  intro H K e
  ext i j
  exact congrArg (fun X : Mat (n + 1) => X i.succ j.succ) e

lemma extend_one : extend (1 : Mat n) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.one_apply]
  exact Ne.symm (Fin.succ_ne_zero _)

lemma extend_transpose (H : Mat n) : extend Hᵀ = (extend H)ᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

lemma extend_mul (H K : Mat n) : extend (H * K) = extend H * extend K := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

lemma extend_det (H : Mat n) : (extend H).det = H.det := by
  have minor : (extend H).submatrix (0 : Fin (n + 1)).succAbove Fin.succ = H := by
    ext i j
    simp
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, minor]
  simp

lemma extend_iff (H : Mat n) :
    extend H ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ ↔
      H ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_specialOrthogonalGroup_iff,
    Matrix.mem_orthogonalGroup_iff', Matrix.mem_orthogonalGroup_iff',
    extend_det, ← extend_transpose, ← extend_mul]
  have one : (1 : Mat (n + 1)) = extend (1 : Mat n) := extend_one.symm
  rw [one, extend_injective.eq_iff]

/-- Include SO(n) as the block subgroup fixing the first vector. -/
def includeSO (n : ℕ) : C(SO n, SO (n + 1)) :=
  ⟨fun H => ⟨extend H.val, (extend_iff _).mpr H.property⟩, by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_subtype_val.matrix_elem _ _⟩

lemma include_injective : Function.Injective (includeSO n) :=
  fun _ _ e => Subtype.ext (extend_injective (congrArg Subtype.val e))

lemma orthogonal (A : SO n) : A.valᵀ * A.val = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1

lemma unit_column (A : SO (n + 1)) : UnitCol (column A) := by
  have e := congrArg (fun X : Mat (n + 1) => X 0 0) (orthogonal A)
  simpa [UnitCol, column, pow_two, Matrix.mul_apply] using e

lemma column_one (n : ℕ) : column (1 : SO (n + 1)) = pole n := by
  funext i
  change (1 : Mat (n + 1)) i 0 = pole n i
  simp [pole, Pi.single_apply, Matrix.one_apply]

lemma column_include (H : SO n) : column (includeSO n H) = pole n := by
  funext i
  change extend H.val i 0 = pole n i
  cases i using Fin.cases <;> simp [pole]

/-- If the first column is the first unit vector, orthogonality
forces the same entries in the first row. -/
lemma first_row (A : SO (n + 1)) (h : column A = pole n) (j : Fin (n + 1)) :
    A.val 0 j = if (0 : Fin (n + 1)) = j then 1 else 0 := by
  have e := congrArg (fun X : Mat (n + 1) => X 0 j) (orthogonal A)
  change (A.valᵀ * A.val) 0 j = (1 : Mat (n + 1)) 0 j at e
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  change (∑ i, column A i * A.val i j) = _ at e
  rw [h] at e
  simpa [pole, Pi.single_apply, ite_mul] using e

lemma stabilizer (A : SO (n + 1)) (h : column A = pole n) :
    ∃ H : SO n, includeSO n H = A := by
  let K : Mat n := A.val.submatrix Fin.succ Fin.succ
  have e : extend K = A.val := by
    ext i j
    cases j using Fin.cases with
    | zero =>
      change extend K i 0 = column A i
      rw [h]
      cases i using Fin.cases <;> simp [pole]
    | succ j =>
      cases i using Fin.cases with
      | zero => rw [row, first_row A h, ite_eq_right (Ne.symm (Fin.succ_ne_zero _))]
      | succ i => rfl
  have k : K ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    (extend_iff K).mp (e.symm ▸ A.property)
  exact ⟨⟨K, k⟩, Subtype.ext e⟩

lemma column_left (A B C : SO (n + 1)) (h : column B = column C) :
    column (A * B) = column (A * C) := by
  funext i
  change (A.val * B.val) i 0 = (A.val * C.val) i 0
  rw [Matrix.mul_apply, Matrix.mul_apply]
  change (∑ j, A.val i j * column B j) = ∑ j, A.val i j * column C j
  rw [h]

def translate (A : SO (n + 1)) : C(SO n, SO (n + 1)) :=
  ⟨fun H => A * includeSO n H, continuous_const.mul (includeSO n).continuous⟩

lemma translate_injective (A : SO (n + 1)) : Function.Injective (translate A) :=
  fun _ _ h => include_injective (mul_left_cancel (a := A) h)

lemma translate_column (A : SO (n + 1)) (H : SO n) :
    column (translate A H) = column A := by
  have h := column_left A (includeSO n H) 1 ((column_include H).trans (column_one n).symm)
  rw [mul_one] at h
  exact h

/-- Two rotations have the same first column exactly when the second
is obtained from the first by multiplication by a block rotation. -/
lemma fiber (A B : SO (n + 1)) :
    B ∈ Set.range (translate A) ↔ column A = column B := by
  constructor
  · rintro ⟨H, rfl⟩
    exact (translate_column A H).symm
  intro h
  have e := column_left A⁻¹ B A h.symm
  rw [inv_mul_cancel, column_one] at e
  obtain ⟨H, k⟩ := stabilizer _ e
  exact ⟨H, show A * includeSO n H = B by rw [k, mul_inv_cancel_left]⟩

/-- There is no need for a preferred boundary point. Take the
constant coordinate vector 1 when at least one coordinate exists. -/
lemma has_side (hn : 0 < n) : ∃ x : Cell n, ‖x.val‖ = 1 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h : ‖fun _ : Fin n => (1 : ℝ)‖ = 1 := by rw [pi_norm_const, norm_one]
  exact ⟨⟨_, mem_closedBall_zero_iff.mpr h.le⟩, h⟩

end Block

/-- The identity is the only special orthogonal 1-by-1 matrix. -/
lemma so_one : Subsingleton (SO 1) := by
  constructor
  intro A B
  have d (U : SO 1) : U.val 0 0 = 1 :=
    (Matrix.det_fin_one U.val).symm.trans
      (Matrix.mem_specialOrthogonalGroup_iff.mp U.property).2
  apply Subtype.ext
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, d A, d B]

/-- A family of rotations covering the unit sphere once away from
the collapsed boundary gives the product-cell attachment for SO. -/
def rotation_attach (hn : 0 < n) (A : C(Cell n, SO (n + 1)))
    (hs : ∀ y : Column (n + 1), UnitCol y → ∃ t, column (A t) = y)
    (he : ∀ t u, column (A t) = column (A u) → t = u ∨ (‖t.val‖ = 1 ∧ ‖u.val‖ = 1))
    (hb : ∀ t : Cell n, ‖t.val‖ = 1 → column (A t) = -pole n) :
    Attachment n (SO n) (SO (n + 1)) where
  chart := ⟨fun z => Block.translate (A z.1) z.2,
    (A.continuous.comp continuous_fst).mul ((Block.includeSO n).continuous.comp continuous_snd)⟩
  onto := by
    intro B
    obtain ⟨t, w⟩ := hs _ (Block.unit_column B)
    obtain ⟨H, e⟩ := (Block.fiber (A t) B).mpr w
    exact ⟨(t, H), e⟩
  same := by
    rintro ⟨t, H⟩ ⟨u, K⟩ h
    change Block.translate (A t) H = Block.translate (A u) K at h
    have c := congrArg column h
    rw [Block.translate_column, Block.translate_column] at c
    rcases he t u c with rfl | w
    · exact Or.inl (Prod.ext rfl (Block.translate_injective _ h))
    exact Or.inr w
  base := Block.translate (A (Block.has_side hn).choose)
  inj := Block.translate_injective _
  side := by
    rintro ⟨t, H⟩ ht
    apply (Block.fiber _ _).mpr
    change _ = column (Block.translate (A t) H)
    rw [Block.translate_column, hb t ht, hb _ (Block.has_side hn).choose_spec]

end HaefligerThurston.Cells

