import FirstOrder.SValue
import FirstOrder.AChain
import FirstOrder.LFit

/-! Finite additivity of the packed class along a track. -/

noncomputable section
namespace HTFirst.S.Track
open FiniteOrderTools.Placement.Linear
open scoped Classical

variable {n p : ℕ} {I D : Type} {Q : I × D → ℝ}

/-- At a selected node read the first or second copy of the saved diagonal. -/
private def joint (t : Track n I D Q) (S T : Set ((I × D) × ℕ))
    (z : I × D × ℕ) : Option (I × D × Bool) :=
  if z.2.2 ≤ t.len (z.1,z.2.1) ∧ ((z.1,z.2.1),z.2.2) ∈ S ∪ T then
    some (z.1, z.2.1, if ((z.1,z.2.1),z.2.2) ∈ S then false else true)
  else none

private lemma joint_fin (t : Track n I D Q) (S T : Set ((I × D) × ℕ)) :
    ∀ u, ((t.joint S T) ⁻¹' {some u}).Finite := by
  intro u
  refine (t.pick_fin (S ∪ T) (u.1,u.2.1)).subset ?_
  intro z hz
  change t.joint S T z = some u at hz
  change t.pick (S ∪ T) z = some (u.1,u.2.1)
  unfold joint at hz
  split at hz
  · rename_i h
    cases hz
    exact ite_eq_left h
  · contradiction

private lemma joint_size (t : Track n I D Q) (S T : Set ((I × D) × ℕ))
    (hQ : ∀ u, 1 ≤ Q u) (i : I) (a : D × ℕ) (u : I × D × Bool)
    (h : t.joint S T (i,a) = some u) :
    Q (u.1,u.2.1) ≤ (t.place hQ).P (i,a) := by
  unfold joint at h
  split at h
  · cases h
    exact le_rfl
  · contradiction

private theorem joint_read (t : Track n I D Q) (S T : Set ((I × D) × ℕ))
    (h : Disjoint S T) (k : ℕ) (x : Arr n (I × D) k) (z : I × D × ℕ) :
    (t.joint S T z).elim (idle n k) ((twin n I D).f x).val =
      (t.pick (S ∪ T) z).elim (idle n k) x.val ∧
    (t.joint S T z).elim (idle n k) ((twin_branch n I D false).f x).val =
      (t.pick S z).elim (idle n k) x.val ∧
    (t.joint S T z).elim (idle n k) ((twin_branch n I D true).f x).val =
      (t.pick T z).elim (idle n k) x.val := by
  rcases z with ⟨i,d,j⟩
  by_cases hl : j ≤ t.len (i,d)
  · by_cases hs : ((i,d),j) ∈ S
    · have ht : ((i,d),j) ∉ T := Set.disjoint_left.mp h hs
      simp [joint, pick, hl, hs, ht, twin_apply, twin_branch_apply, twin_branch_out]
    · by_cases ht : ((i,d),j) ∈ T
      · simp [joint, pick, hl, hs, ht, twin_apply, twin_branch_apply, twin_branch_out]
      · simp [joint, pick, hl, hs, ht]
  · simp [joint, pick, hl]

private theorem joint_linear (t : Track n I D Q) (S T U : Set ((I × D) × ℕ))
    (r : Model.Map (X n (I × D)) (X n (I × D × Bool)))
    (he : ∀ (k : ℕ) (x : Arr n (I × D) k) (z : I × D × ℕ),
      (t.joint S T z).elim (idle n k) (r.f x).val =
        (t.pick U z).elim (idle n k) x.val)
    (x : (X n (I × D)).A) :
    (copySome n (t.joint S T) (t.joint_fin S T)).linear (r.linear x) =
      (copySome n (t.pick U) (t.pick_fin U)).linear x := by
  apply Model.on_gen
    (f := (copySome n (t.joint S T) (t.joint_fin S T)).linear.comp r.linear)
    (g := (copySome n (t.pick U) (t.pick_fin U)).linear)
  intro k y
  rw [AddMonoidHom.comp_apply, Model.Map.linear_gen, Model.Map.linear_gen, Model.Map.linear_gen]
  apply congrArg (Model.gen (M := X n (I × D × ℕ)))
  exact Subtype.ext (funext (he k y))

/-- A single fitted diagonal primitive witnesses additivity on any two disjoint node sets. -/
theorem add (t : Track n I D Q) (X0 : Input n p I D Q)
    (S T : Set ((I × D) × ℕ)) (h : Disjoint S T) :
    t.value X0 (S ∪ T) = t.value X0 S + t.value X0 T := by
  let m := copySome n (t.joint S T) (t.joint_fin S T)
  let L := t.place X0.hQ
  have fit : m.linear X0.W ∈ A.Fits (n := n) L.P :=
    Local.fits_copy L (t.joint S T) (t.joint_fin S T) (t.joint_size S T X0.hQ) X0.Wfit
  have bd := A.pack_boundary (k := p) L (m.grade X0.grade) fit
  have hfull := t.joint_linear S T (S ∪ T) (twin n I D)
    (fun k x z => (t.joint_read S T h k x z).1) X0.z
  have hleft := t.joint_linear S T S (twin_branch n I D false)
    (fun k x z => (t.joint_read S T h k x z).2.1) X0.z
  have hright := t.joint_linear S T T (twin_branch n I D true)
    (fun k x z => (t.joint_read S T h k x z).2.2) X0.z
  rw [m.commute, X0.diag] at bd
  simp only [m, map_sub, hfull, hleft, hright] at bd
  unfold value
  rw [← map_add, val_eq, sub_add_eq_sub_sub]
  exact bd

theorem empty (t : Track n I D Q) (X0 : Input n p I D Q) : t.value X0 ∅ = 0 := by
  have h := t.add X0 ∅ ∅ (by simp)
  rw [Set.empty_union] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

end HTFirst.S.Track
