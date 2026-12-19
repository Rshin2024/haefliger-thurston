import DerivativeQuestion
import DerivativePair
import HTPairs

/-!
# The normal derivative lifts through dimension 2n + 1 up to homotopy

No regularization theorem is involved. The comparison path on an
arbitrary subcomplex is prescribed along with the map on it.
-/
noncomputable section
namespace PlainHaefliger
open scoped Topology unitInterval
open HaefligerThurston DerivativeLift
open Cells Topology Set

lemma linear_joined (n : ℕ) (z : BGL n) : Joined z (vertex n) := by
  open Geometric Geometric.LiftFrame in
    have h (y : Geometric.BGL n) : Joined y (Geometric.vertex n) := by
      obtain ⟨r,hr⟩ := ReadCut.exists_live (bar (Geometric.GL (Model n))) y
      exact ⟨⟨anchored _ r y 1,anchored_start hr 1,anchored_end hr 1⟩⟩
  have e := (h (linearHomeo n z)).map (linearHomeo n).symm.continuous
  rwa [← linear_vertex,(linearHomeo n).symm_apply_apply,
    (linearHomeo n).symm_apply_apply] at e

theorem derivative_disks (n : ℕ) : Fills (finish (normal n)) (2*n+1) :=
  moving (linear_joined n) (cells_fill n)

/-- Extension of prescribed lifts and their prescribed homotopies for the
normal map, through dimension one greater than the connectivity range. -/
theorem derivative_lift : DerivativeQuestion := by
  intro n X _ _ A _ h b a H e
  let origin : Total (normal n) := ⟨(basepoint n).val,(basepoint n).property.1⟩
  exact DerivativeLift.pair origin (derivative_disks n) h b a H e

theorem classify (n : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (h : Bound (univ : Set X) (2*n+1))
    (b : C(X,BGL n)) :
    ∃ a : C(X,BGamma n), (⟨normal n,normal_continuous n⟩ : C(BGamma n,BGL n)).comp a
      |>.Homotopic b := by
  let z := basepoint n
  obtain ⟨a,H,e,_⟩ := derivative_lift n X ∅ h b
    (ContinuousMap.const _ z.val.1) (ContinuousMap.const _ z.val.2)
    (fun w => (notMem_empty _ w.property).elim)
  exact ⟨a,⟨{
    toFun := fun t => H t.2 t.1
    continuous_toFun := (H.continuous.comp continuous_snd).eval continuous_fst
    map_zero_left := fun x => (e x).1
    map_one_left := fun x => (e x).2 }⟩⟩

#print DerivativeQuestion
#check derivative_lift
#check classify
#print axioms DerivativeLift.endpoint_prism
#print axioms DerivativeLift.moving
#print axioms DerivativeLift.pair
#print axioms linear_joined
#print axioms derivative_disks
#print axioms derivative_lift
#print axioms classify

end PlainHaefliger
