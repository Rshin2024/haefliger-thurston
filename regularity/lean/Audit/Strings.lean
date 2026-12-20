import Audit.StringsFace
import Audit.Operations
import Audit.Normal

/-!
# The all-pairs germ nerve is the ordinary topological nerve

The comparison keeps every object and every consecutive arrow. It intertwines
the faces, including the source, target and two-arrow composition maps.
-/

noncomputable section
namespace RegularityProfile.Audit

variable [Regularity] {n k : ℕ}

theorem continuous_germLeg (i : V k) :
    Continuous (fun p : GermString n k => germLeg p i) := by
  induction i using Fin.induction with
  | zero =>
    simp only [germLeg_zero]
    exact continuous_identity.comp ((continuous_apply 0).comp continuous_subtype_val.fst)
  | succ i ih =>
    simp only [germLeg_succ]
    exact continuous_compG (a:=fun p : GermString n k => germLeg p i.castSucc)
      (b:=fun p => p.val.2 i) ih ((continuous_apply i).comp continuous_subtype_val.snd)
      (fun p => (germLeg_ends p i.castSucc).2.trans (p.property i).1.symm)

theorem continuous_completeString : Continuous (completeString (n:=n) (k:=k)) := by
  apply Continuous.subtype_mk
  refine continuous_subtype_val.fst.prodMk (continuous_pi fun i => continuous_pi fun j => ?_)
  exact continuous_compG (a:=fun p : GermString n k => invG (germLeg p i))
    (b:=fun p => germLeg p j) (continuous_invG.comp (continuous_germLeg i))
    (continuous_germLeg j) (fun p => germLeg_match p i j)

/-- All degrees, with both sides given their specified subspace topologies. -/
def germStringHomeo (n k : ℕ) : GermNerve n k ≃ₜ GermString n k where
  toFun := adjacent
  invFun := completeString
  left_inv := complete_adjacent
  right_inv := adjacent_complete
  continuous_toFun := continuous_adjacent
  continuous_invFun := continuous_completeString

theorem germStringHomeo_vertex (p : GermNerve n k) (i : V k) :
    (germStringHomeo n k p).val.1 i = p.val.1 i := rfl

theorem germStringHomeo_arrow (p : GermNerve n k) (i : Fin k) :
    (germStringHomeo n k p).val.2 i = p.val.2 i.castSucc i.succ := rfl

theorem germStringHomeo_face (p : GermNerve n (k+1)) (i : V (k+1)) :
    germStringHomeo n k (germFace n k i p) =
      stringFace n k i (germStringHomeo n (k+1) p) :=
  (stringFace_adjacent p i).symm

theorem continuous_stringFace (n k : ℕ) (i : V (k+1)) :
    Continuous (stringFace n k i) :=
  continuous_adjacent.comp ((germFace_continuous n k i).comp continuous_completeString)

/-- In degree zero the nerve is the original Euclidean object space. -/
def germZeroHomeo (n : ℕ) : GermNerve n 0 ≃ₜ E n :=
  (germStringHomeo n 0).trans (emptyStringHomeo n)

theorem germZeroHomeo_apply (p : GermNerve n 0) : germZeroHomeo n p = p.val.1 0 := rfl

/-- For a positive degree one can also omit the vertex coordinates. -/
def germArrowsHomeo (n k : ℕ) : GermNerve n (k+1) ≃ₜ ComposableGerms n k :=
  (germStringHomeo n (k+1)).trans (forgetObjectsHomeo n k)

theorem germArrowsHomeo_apply (p : GermNerve n (k+1)) (i : Fin (k+1)) :
    (germArrowsHomeo n k p).val i = p.val.2 i.castSucc i.succ := rfl

def germOneHomeo (n : ℕ) : GermNerve n 1 ≃ₜ Arrow n :=
  (germArrowsHomeo n 0).trans (singletonHomeo n)

theorem germOneHomeo_apply (p : GermNerve n 1) : germOneHomeo n p = p.val.2 0 1 := rfl

theorem germFace_target (p : GermNerve n 1) :
    germZeroHomeo n (germFace n 0 0 p) = target (germOneHomeo n p) :=
  (p.property.1 0 1).2.symm

theorem germFace_source (p : GermNerve n 1) :
    germZeroHomeo n (germFace n 0 1 p) = source (germOneHomeo n p) :=
  (p.property.1 0 1).1.symm

theorem germFace_composite (p : GermNerve n 2) :
    Composite ((germArrowsHomeo n 1 p).val 0) ((germArrowsHomeo n 1 p).val 1)
      (germOneHomeo n (germFace n 1 1 p)) :=
  p.property.2.2 0 1 2

end RegularityProfile.Audit

