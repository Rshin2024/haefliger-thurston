import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.UnitInterval

/-!
# Path classes and continuous families with a common endpoint

These lemmas use only ordinary path homotopies relative to both ends.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.RankOne
open scoped Topology unitInterval

variable {Y : Type} [TopologicalSpace Y] {o a b c : Y}

lemma cancel_left (p : Path a b) {q r : Path b c}
    (h : (p.trans q).Homotopic (p.trans r)) : q.Homotopic r := by
  have v (u : Path b c) : (p.symm.trans (p.trans u)).Homotopic u :=
    (Path.Homotopic.trans_assoc p.symm p u).symm.trans
      (((Path.Homotopic.symm_trans p).hcomp (.refl u)).trans (Path.Homotopic.refl_trans u))
  exact (v q).symm.trans (((Path.Homotopic.refl p.symm).hcomp h).trans (v r))

lemma cancel_right {q r : Path a b} (p : Path b c)
    (h : (q.trans p).Homotopic (r.trans p)) : q.Homotopic r := by
  have v (u : Path a b) : ((u.trans p).trans p.symm).Homotopic u :=
    (Path.Homotopic.trans_assoc u p p.symm).trans
      (((Path.Homotopic.refl u).hcomp (Path.Homotopic.trans_symm p)).trans
        (Path.Homotopic.trans_refl u))
  exact (v q).symm.trans ((h.hcomp (.refl p.symm)).trans (v r))

lemma family (p : I → Path a b) (h : Continuous (fun z : I × I => p z.1 z.2)) :
    (p 0).Homotopic (p 1) := by
  refine ⟨{
    toFun := fun z => p z.1 z.2
    continuous_toFun := h
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl
    prop' := ?_ }⟩
  rintro s t (rfl|e)
  · exact (p s).source.trans (p 0).source.symm
  change t = 1 at e
  subst t
  exact (p s).target.trans (p 0).target.symm

lemma parallel {y : I → Y} (p q : ∀ t, Path o (y t))
    (hp : Continuous (fun z : I × I => p z.1 z.2))
    (hq : Continuous (fun z : I × I => q z.1 z.2))
    (e : (p 1).Homotopic (q 1)) : (p 0).Homotopic (q 0) := by
  let r (t : I) := (p t).trans (q t).symm
  have h : Continuous (fun z : I × I => r z.1 z.2) :=
    Path.trans_continuous_family p hp _ (Path.symm_continuous_family q hq)
  apply cancel_right (q 0).symm
  exact (family r h).trans ((e.hcomp (.refl _)).trans
    ((Path.Homotopic.trans_symm _).trans (Path.Homotopic.trans_symm _).symm))

lemma pi_one (y : Y) (h : ∀ p : Path y y, p.Homotopic (Path.refl y)) :
    Subsingleton (π_ 1 Y y) := by
  suffices Subsingleton (FundamentalGroup Y y) from
    (HomotopyGroup.pi1EquivFundamentalGroup (X:=Y) (x:=y)).injective.subsingleton
  change Subsingleton (Path.Homotopic.Quotient y y)
  constructor
  intro p q
  obtain ⟨a,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨b,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  exact Path.Homotopic.Quotient.eq.mpr ((h a).trans (h b).symm)

end FiniteOrderTools.FiniteGerms.RankOne
