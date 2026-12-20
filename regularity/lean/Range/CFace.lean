import Range.Base

/-! Unsigned face operators and Moore chains in a fixed degree. -/
noncomputable section
namespace HTRange
open FiniteOrderTools FiniteOrderTools.Placement.Linear
open Finsupp

/-- Extension to integral chains of restriction along any list of vertices. -/
def pullLin (M : Model) {k p : ℕ} (u : Fin (k+1) → Fin (p+1)) :
    M.C p →ₗ[ℤ] M.C k :=
  linearCombination ℤ (fun x => Model.basis (M.pull x u))

/-- Delete one vertex, without the alternating sign. -/
abbrev faceCFinsupp (M : Model) {k : ℕ} (i : Fin (k+2)) :
    M.C (k+1) →ₗ[ℤ] M.C k :=
  pullLin M i.succAbove

/-- The individual face chains vanish. There are no faces to test in degree zero. -/
def Moore (M : Model) : {p : ℕ} → M.C p → Prop
  | 0, _ => True
  | k+1, z => ∀ i : Fin (k+2), faceCFinsupp M i z = 0

variable {M : Model} {j k p : ℕ}

theorem pullLin_basis (u : Fin (k+1) → Fin (p+1)) (x : M.obj p) :
    pullLin M u (Model.basis x) = Model.basis (M.pull x u) := by
  rw [pullLin, Model.basis, linearCombination_single, one_smul]

theorem faceCFinsupp_basis (i : Fin (k+2)) (x : M.obj (k+1)) :
    faceCFinsupp M i (Model.basis x) = Model.basis (M.pull x i.succAbove) :=
  pullLin_basis _ _

theorem pullLin_comp (u : Fin (k+1) → Fin (p+1)) (v : Fin (j+1) → Fin (k+1))
    (z : M.C p) :
    pullLin M v (pullLin M u z) = pullLin M (u ∘ v) z := by
  apply AffinePlot.on_support ((pullLin M v).comp (pullLin M u)) (pullLin M (u ∘ v)) z
  intro x _
  change pullLin M v (pullLin M u (Model.basis x)) = pullLin M (u ∘ v) (Model.basis x)
  rw [pullLin_basis, pullLin_basis, pullLin_basis, M.comp]

theorem pullLin_id (z : M.C p) : pullLin M id z = z := by
  apply AffinePlot.on_support (pullLin M id) LinearMap.id z
  intro x _
  change pullLin M id (Model.basis x) = Model.basis x
  rw [pullLin_basis, M.identity]

theorem bd_eq_sum_faceCFinsupp (z : M.C (k+1)) :
    M.bd k z = ∑ i : Fin (k+2), (-1 : ℤ)^i.val • faceCFinsupp M i z := by
  let L := ∑ i : Fin (k+2), (-1 : ℤ)^i.val • faceCFinsupp M i
  suffices e : M.bd k z = L z by
    simpa only [L, LinearMap.sum_apply, LinearMap.smul_apply] using e
  apply AffinePlot.on_support (M.bd k) L z
  intro x _
  change M.bd k (Model.basis x) = L (Model.basis x)
  simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, Model.bd_basis, faceCFinsupp_basis]

theorem moore_iff {z : M.C (k+1)} :
    Moore M z ↔ ∀ i : Fin (k+2), faceCFinsupp M i z = 0 := Iff.rfl

theorem Moore.face {z : M.C (k+1)} (hz : Moore M z) (i : Fin (k+2)) :
    faceCFinsupp M i z = 0 :=
  moore_iff.mp hz i

theorem Moore.bd {z : M.C (k+1)} (hz : Moore M z) : M.bd k z = 0 := by
  rw [bd_eq_sum_faceCFinsupp]
  exact Finset.sum_eq_zero fun i _ => by rw [hz.face, smul_zero]

end HTRange
