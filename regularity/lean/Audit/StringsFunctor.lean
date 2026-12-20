import Audit.Strings

/-!
# Vertex substitutions in the ordinary germ nerve

Transport of every vertex substitution also checks the identities for
faces and degeneracies. The face quotient still uses only deletions.
-/

noncomputable section
namespace RegularityProfile.Audit
variable [Regularity] {n k l m : ℕ}

def stringRestrict (n : ℕ) (u : V k → V l) (p : GermString n l) : GermString n k :=
  adjacent (germRestrict n u (completeString p))

theorem stringRestrict_continuous (n : ℕ) (u : V k → V l) :
    Continuous (stringRestrict n u) :=
  continuous_adjacent.comp ((germRestrict_continuous n u).comp continuous_completeString)

theorem germStringHomeo_restrict (u : V k → V l) (p : GermNerve n l) :
    germStringHomeo n k (germRestrict n u p) = stringRestrict n u (germStringHomeo n l p) := by
  change adjacent _ = adjacent (germRestrict n u (completeString (adjacent p)))
  rw [complete_adjacent]

theorem stringRestrict_id (p : GermString n k) : stringRestrict n id p = p :=
  adjacent_complete p

theorem stringRestrict_comp (u : V k → V l) (v : V l → V m) (p : GermString n m) :
    stringRestrict n u (stringRestrict n v p) = stringRestrict n (v ∘ u) p := by
  simp only [stringRestrict, complete_adjacent, germRestrict_comp]

theorem stringRestrict_face (p : V (k+1)) (s : GermString n (k+1)) :
    stringRestrict n p.succAbove s = stringFace n k p s := rfl

theorem stringFace_face (p : V (k+2)) (q : V (k+1)) (s : GermString n (k+2)) :
    stringFace n k (q.predAbove p) (stringFace n (k+1) (p.succAbove q) s) =
      stringFace n k q (stringFace n (k+1) p s) := by
  simp only [← stringRestrict_face, stringRestrict_comp]
  have he : (p.succAbove q).succAbove ∘ (q.predAbove p).succAbove =
      p.succAbove ∘ q.succAbove := funext (Fin.succAbove_succAbove_succAbove_predAbove p q)
  rw [he]

/-- Repeating a vertex inserts the unit in its own slot. -/
theorem stringRepeat_unit (p : V k) (s : GermString n k) :
    (stringRestrict n p.predAbove s).val.2 p = identity (s.val.1 p) := by
  change (completeString s).val.2 (p.predAbove p.castSucc) (p.predAbove p.succ) = _
  rw [Fin.predAbove_castSucc_of_le _ _ le_rfl, Fin.predAbove_succ_of_le _ _ le_rfl]
  exact (completeString s).property.2.1 p

theorem stringRepeat_before (p i : V k) (h : i < p) (s : GermString n k) :
    (stringRestrict n p.predAbove s).val.2 i = s.val.2 (i.castPred (Fin.ne_last_of_lt h)) := by
  change (completeString s).val.2 (p.predAbove i.castSucc) (p.predAbove i.succ) = _
  rw [Fin.predAbove_castSucc_of_le _ _ h.le, Fin.predAbove_succ_of_lt _ _ h]
  have e := congrArg (fun t : GermString n k => t.val.2 (i.castPred (Fin.ne_last_of_lt h)))
    (adjacent_complete s)
  refine Eq.trans ?_ e
  change (completeString s).val.2 _ _ =
    (completeString s).val.2 (i.castPred (Fin.ne_last_of_lt h)).castSucc
      (i.castPred (Fin.ne_last_of_lt h)).succ
  rw [Fin.castSucc_castPred]
  exact congrArg ((completeString s).val.2 i) (Fin.ext rfl)

theorem stringRepeat_after (p i : V k) (h : p < i) (s : GermString n k) :
    (stringRestrict n p.predAbove s).val.2 i = s.val.2 (i.pred (Fin.ne_zero_of_lt h)) := by
  change (completeString s).val.2 (p.predAbove i.castSucc) (p.predAbove i.succ) = _
  rw [Fin.predAbove_castSucc_of_lt _ _ h, Fin.predAbove_succ_of_le _ _ h.le]
  have e := congrArg (fun t : GermString n k => t.val.2 (i.pred (Fin.ne_zero_of_lt h)))
    (adjacent_complete s)
  refine Eq.trans ?_ e
  change (completeString s).val.2 _ _ =
    (completeString s).val.2 (i.pred (Fin.ne_zero_of_lt h)).castSucc (i.pred (Fin.ne_zero_of_lt h)).succ
  rw [Fin.succ_pred]
  exact congrArg (fun j => (completeString s).val.2 j i) (Fin.ext rfl)

end RegularityProfile.Audit
