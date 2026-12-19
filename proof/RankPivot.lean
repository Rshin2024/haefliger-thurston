import RankScaled
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! Maximal surviving minors on a pair of subspaces of a chain group. -/
noncomputable section
namespace HaefligerThurston.Rank
open Module Matrix

variable {R J M A : Type} {r : ℕ} [CommRing A] [AddCommGroup M] [Module ℝ M]

/-- Indices not chosen as pivot rows or columns. -/
abbrev Other (p : Fin r ↪ J) := {j : J // ∀ i, p i ≠ j}

def enlarge (p : Fin r ↪ J) (b : Other p) : Fin (r+1) ↪ J where
  toFun := Fin.cons b.val p
  inj' := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · next j => exact False.elim (b.property j (by simpa using hij.symm))
    · next i => exact False.elim (b.property i (by simpa using hij))
    · next i j => exact congrArg Fin.succ (p.injective (by simpa using hij))

@[simp] lemma enlarge_zero (p : Fin r ↪ J) (b : Other p) : enlarge p b 0 = b.val := rfl
@[simp] lemma enlarge_succ (p : Fin r ↪ J) (b : Other p) (i : Fin r) :
    enlarge p b i.succ = p i := by
  change Fin.cons (α:=fun _ => J) b.val p i.succ = _
  rw [Fin.cons_succ]
structure Pivot (R J : Type) (r : ℕ) where
  row : Fin r ↪ R
  col : Fin r ↪ J

namespace Pivot
variable (p : Pivot R J r)

def square (Y : R → J → A) : Matrix (Fin r) (Fin r) A := of fun a b => Y (p.row a) (p.col b)

def ext (i : Other p.row) (b : Other p.col) : Pivot R J (r+1) :=
  ⟨enlarge p.row i, enlarge p.col b⟩

omit [CommRing A] in
lemma entry (Y : R → J → A) (a b : Fin r) : p.square Y a b = Y (p.row a) (p.col b) := rfl

lemma along_first_row (Y : R → J → A) (i : Other p.row) (b : Other p.col) :
    ∃ c : Fin r → A, ((p.ext i b).square Y).det =
       (p.square Y).det * Y i.val b.val + ∑ j, Y i.val (p.col j) * c j := by
  let D := (p.ext i b).square Y
  have e : D.submatrix Fin.succ (0:Fin (r+1)).succAbove = p.square Y := by
    ext a j
    simp [D,submatrix_apply,entry,ext]
  refine ⟨fun j => (-1)^j.succ.val * (D.submatrix Fin.succ j.succ.succAbove).det,?_⟩
  change D.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ,e]
  congr 1
  · have d : D 0 0 = Y i.val b.val := by simp [D,entry,ext]
    rw [d]; simp [mul_comm]
  · apply Finset.sum_congr rfl
    intro j _
    have d : D 0 j.succ = Y i.val (p.col j) := by simp [D,entry,ext]
    rw [d];ring

lemma le_columns [Fintype J] (p : Pivot R J r) : r ≤ Fintype.card J := by
  simpa using Fintype.card_le_of_injective p.col p.col.injective

end Pivot

def scalarMinor (φ : A →+* End ℝ M) (Y : R → J → A) (p : Pivot R J r) :=
  φ (p.square Y).det

theorem largest [Fintype J] (φ : A →+* End ℝ M) (Y : R → J → A)
    (Z B : Submodule ℝ M) (hn : ¬ Z ≤ B) :
    ∃ r : ℕ, ∃ p : Pivot R J r, (∃ v ∈ Z, ∀ n : ℕ, (scalarMinor φ Y p)^[n] v ∉ B) ∧
      (∀ q : Pivot R J (r+1), ∀ v ∈ Z, ∃ n : ℕ, (scalarMinor φ Y q)^[n] v ∈ B) := by
  classical
  let P := fun i => ∃ p : Pivot R J i, ∃ v ∈ Z, ∀ n : ℕ, (scalarMinor φ Y p)^[n] v ∉ B
  have h : P 0 := by
    obtain ⟨v,hv,o⟩ := SetLike.not_le_iff_exists.mp hn
    let p : Pivot R J 0 := ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩, ⟨Fin.elim0,fun i => Fin.elim0 i⟩⟩
    refine ⟨p,v,hv,fun n => ?_⟩
    rw [scalarMinor,Matrix.det_fin_zero,map_one,←Module.End.coe_pow,one_pow,Module.End.one_apply]
    exact o
  let i := Nat.findGreatest P (Fintype.card J)
  obtain ⟨p,hp⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card J)) h
  refine ⟨i,p,hp,?_⟩
  intro q v hv
  by_contra! hq
  have e : i+1 ≤ i := Nat.le_findGreatest q.le_columns (show P (i+1) from ⟨q,v,hv,hq⟩)
  omega
end HaefligerThurston.Rank
