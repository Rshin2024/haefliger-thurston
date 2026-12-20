import Audit.StringsData
import Audit.GermCancel

/-!
# Recovering every edge from consecutive germs

The path from the first vertex to i is built by successive composition.
To travel from i to j, reverse the path to i and follow the path to j.
-/

noncomputable section
namespace RegularityProfile.Audit

variable [Regularity] {n k : ℕ}

def germLeg (p : GermString n k) : V k → Arrow n :=
  Fin.induction (motive := fun _ => Arrow n)
    (identity (p.val.1 0)) (fun i a => compG a (p.val.2 i))

theorem germLeg_zero (p : GermString n k) :
    germLeg p 0 = identity (p.val.1 0) := rfl

theorem germLeg_succ (p : GermString n k) (i : Fin k) :
    germLeg p i.succ = compG (germLeg p i.castSucc) (p.val.2 i) :=
  Fin.induction_succ ..

theorem germLeg_ends (p : GermString n k) (i : V k) :
    source (germLeg p i) = p.val.1 0 ∧ target (germLeg p i) = p.val.1 i := by
  induction i using Fin.induction with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have h := ih.2.trans (p.property i).1.symm
    rw [germLeg_succ, source_compG h, target_compG h]
    exact ⟨ih.1,(p.property i).2⟩

theorem germLeg_match (p : GermString n k) (i j : V k) :
    target (invG (germLeg p i)) = source (germLeg p j) :=
  (target_invG _).trans ((germLeg_ends p i).1.trans (germLeg_ends p j).1.symm)

private theorem ratio_composite {a b c : Arrow n} (e : target (invG a) = source b)
    (h : target (invG b) = source c) :
    Composite (compG (invG a) b) (compG (invG b) c) (compG (invG a) c) := by
  have hb : target b = source (compG (invG b) c) :=
    ((source_compG h).trans (source_invG b)).symm
  refine composite_iff.mpr ⟨(target_compG e).trans hb, ?_⟩
  rw [compG_assoc e hb, ← compG_assoc (source_invG b).symm h, compG_invG,
    (target_invG b).symm.trans h, identity_compG]

def completeString (p : GermString n k) : GermNerve n k := by
  refine ⟨(p.val.1, fun i j => compG (invG (germLeg p i)) (germLeg p j)), ?_, ?_, ?_⟩
  · intro i j
    have e := germLeg_match p i j
    exact ⟨(source_compG e).trans ((source_invG _).trans (germLeg_ends p i).2),
      (target_compG e).trans (germLeg_ends p j).2⟩
  · intro i
    exact (invG_compG _).trans (congrArg identity (germLeg_ends p i).2)
  · exact fun i j l => ratio_composite (germLeg_match p i j) (germLeg_match p j l)

theorem germLeg_adjacent (p : GermNerve n k) (i : V k) :
    germLeg (adjacent p) i = p.val.2 0 i := by
  induction i using Fin.induction with
  | zero => exact (p.property.2.1 0).symm
  | succ i ih =>
    rw [germLeg_succ, ih]
    exact compG_eq (p.property.2.2 0 i.castSucc i.succ)

theorem complete_adjacent (p : GermNerve n k) : completeString (adjacent p) = p := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext i j
  change compG (invG (germLeg (adjacent p) i)) (germLeg (adjacent p) j) = _
  rw [germLeg_adjacent, germLeg_adjacent, ← compG_eq (p.property.2.2 0 i j)]
  exact invG_compG_left (composite_match (p.property.2.2 0 i j))

theorem adjacent_complete (p : GermString n k) : adjacent (completeString p) = p := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext i
  change compG (invG (germLeg p i.castSucc)) (germLeg p i.succ) = _
  rw [germLeg_succ]
  exact invG_compG_left ((germLeg_ends p i.castSucc).2.trans (p.property i).1.symm)

end RegularityProfile.Audit
