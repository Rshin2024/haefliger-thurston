import FiniteDirect.Order
import FiniteDirect.GermStringsGroup
import FiniteDirect.GermStringsPath

/-!
# Face and degeneracy formulas in adjacent coordinates

Deleting vertex p keeps the edges before the gap, shifts the edges
after it, and composes the two incident arrows at an interior gap.
Repeating a vertex inserts its identity. The formulas include the
two end faces and the empty edge set in degree zero.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology
namespace Nerve

variable {k m : ℕ}

variable {A : Type}

/-- The new edge at i after deleting vertex p. -/
def omitAt (a : Fin (k+1) → A) (merged : Fin k → A) (p : IX (k+1)) (i : Fin k) :=
  if i.val+1 < p.val then a i.castSucc
  else if p.val ≤ i.val then a i.succ
  else merged i

omit [FiniteDirect.Regularity] in
lemma omit_formula (a : IX (k+1) → IX (k+1) → A) (p : IX (k+1)) (i : Fin k) :
    a (p.succAbove i.castSucc) (p.succAbove i.succ) =
      omitAt (fun j => a j.castSucc j.succ) (fun j => a j.castSucc.castSucc j.succ.succ) p i := by
  unfold omitAt
  split
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val < p.val; omega),
      Fin.succAbove_of_castSucc_lt _ _ (by change i.val+1 < p.val; omega)]
    rfl
  split
  · rw [Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ i.val; omega),
      Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ i.val+1; omega)]
    rfl
  rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val < p.val; omega),
    Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ i.val+1; omega)]

/-- The new edge at i after repeating vertex p. -/
def repeatAt (a : Fin k → A) (idAt : A) (p i : IX k) : A :=
  if h : i < p then a (i.castPred (Fin.ne_last_of_lt h))
  else if h : p < i then a (i.pred (Fin.ne_zero_of_lt h))
  else idAt

omit [FiniteDirect.Regularity] in
lemma repeat_formula (a : IX k → IX k → A) (p i : IX k) :
    a (p.predAbove i.castSucc) (p.predAbove i.succ) =
      repeatAt (fun j => a j.castSucc j.succ) (a p p) p i := by
  rcases lt_trichotomy i p with h | h | h
  · rw [repeatAt,dite_eq_left h,Fin.predAbove_castSucc_of_le _ _ h.le,
      Fin.predAbove_succ_of_lt _ _ h,Fin.castSucc_castPred]
    rfl
  · subst i
    simp [repeatAt]
  rw [repeatAt,dite_eq_right (not_lt.mpr h.le),dite_eq_left h,Fin.predAbove_castSucc_of_lt _ _ h,
    Fin.predAbove_succ_of_le _ _ h.le,Fin.succ_pred]
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- Two consecutive edges in source-to-target order. -/
def merge (x : Paths E (k+1)) (i : Fin k) : Arrow E :=
  ((step x i.castSucc).follow (step x i.succ)).val

lemma merge_eq (x : Paths E (k+1)) (i : Fin k) :
    RepresentsProduct (x.val.2 i.castSucc) (x.val.2 i.succ) (merge x i) :=
  Link.witness (step x i.castSucc) (step x i.succ)

lemma long_edge (x : Strings E (k+1)) (i : Fin k) :
    x.val.2 i.castSucc.castSucc i.succ.succ = merge (edges x) i :=
  unique_product (x.property.product _ i.castSucc.succ _) (merge_eq (edges x) i)

lemma edges_face (x : Strings E (k+1)) (p : IX (k+1)) :
    (edges (restrictΓ E p.succAbove x)).val.2 =
      omitAt (edges x).val.2 (merge (edges x)) p := by
  funext i
  rw [edges_restrict,omit_formula x.val.2 p i]
  exact congrArg (fun f => omitAt (edges x).val.2 f p i) (funext (long_edge x))

lemma edges_repeat (x : Strings E k) (p : IX k) :
    (edges (restrictΓ E p.predAbove x)).val.2 =
      repeatAt (edges x).val.2 (unit (x.val.1 p)) p := by
  funext i
  rw [edges_restrict,repeat_formula x.val.2 p i,x.property.identity]
  rfl

variable {G : Type} [Group G]


def mergeG (a : Fin (k+1) → G) (i : Fin k) := a i.succ * a i.castSucc

variable [TopologicalSpace G]

omit [FiniteDirect.Regularity] in
lemma edgesG_face (x : Lists G (k+1)) (p : IX (k+1)) :
    edgesG (restrictG G p.succAbove x) =
      omitAt (edgesG x) (mergeG (edgesG x)) p := by
  funext i
  rw [edgesG_restrict,omit_formula x.val p i]
  exact congrArg (fun f => omitAt (edgesG x) f p i)
    (funext fun j => x.property.product j.castSucc.castSucc j.castSucc.succ j.succ.succ)

omit [FiniteDirect.Regularity] in
lemma edgesG_repeat (x : Lists G k) (p : IX k) :
    edgesG (restrictG G p.predAbove x) = repeatAt (edgesG x) 1 p := by
  funext i
  rw [edgesG_restrict,repeat_formula x.val p i,x.property.identity]
  rfl

end Nerve
end FiniteOrderTools.FiniteGerms
