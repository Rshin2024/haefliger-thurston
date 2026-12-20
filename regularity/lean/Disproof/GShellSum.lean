import FiniteDirect.Cylinder
import FiniteDirect.RecoveryCone

/-! Summing cone shells recovers the original integral cycle. -/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip FiniteTransport FiniteTransport.Box FiniteDirect.Recovery
variable [FiniteDirect.Regularity]

/-- The faces after the front give the negative of the cone applied to
the boundary. For a cycle those terms cancel with their integral signs. -/
theorem shell_sum {n k : ℕ} (c : Cone.Op n k) (z : (obj (center n)).Ch (k+1))
    (hz : (obj (center n)).d k z = 0) :
    Finsupp.linearCombination ℤ (fun x : Cell n (k+1) => shell (Cone.faces c x)) z = z := by
  let X := obj (center n)
  let L : X.Ch k →ₗ[ℤ] X.Ch (k+1) :=
    Finsupp.linearCombination ℤ fun x => X.gen (c x)
  let S : X.Ch (k+1) →ₗ[ℤ] X.Ch (k+1) :=
    Finsupp.linearCombination ℤ fun x => shell (Cone.faces c x)
  have lift_gen (x : X.simplex k) : L (X.gen x) = X.gen (c x) := by
    simp only [L, Obj.gen, Finsupp.linearCombination_single, one_smul]
  have shell_gen (x : X.simplex (k+1)) : S (X.gen x) = shell (Cone.faces c x) := by
    simp only [S, Obj.gen, Finsupp.linearCombination_single, one_smul]
  have h : S z = z - L (X.d k z) := by
    refine Obj.on_support S (LinearMap.id - L.comp (X.d k)) z ?_
    intro x _
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      shell_gen, X.d_gen, shell, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_smul, pow_succ, mul_neg_one,
      neg_smul, Cone.faces_zero c x, Cone.faces_succ c x, Finset.sum_neg_distrib,
      map_sum, map_zsmul, lift_gen, sub_eq_add_neg]
    rfl
  change S z = z
  change X.d k z = 0 at hz
  rw [h, hz, map_zero, sub_zero]

end HTNegative.Reverse
