import FiniteDirect.Order
import FiniteDirect.ReadCutBasic

/-!
# Concatenation of weighted vertex lists

Keep all old vertices with total weight 1−u, then add the new vertices
with total weight u. The two blocks retain their given orders.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.ReadCut
open scoped Topology unitInterval
open Hur (S insert)
variable {k m l : ℕ}

abbrev dim (k m : ℕ) := k + 1 + m

def head (m : ℕ) (i : IX k) : IX (dim k m) := Fin.castAdd (m+1) i
def tail (k : ℕ) (j : IX m) : IX (dim k m) := Fin.natAdd (k+1) j

omit [FiniteDirect.Regularity] in
lemma head_mono (k m : ℕ) : StrictMono (head (k := k) m) :=
  fun _ _ h => h

omit [FiniteDirect.Regularity] in
lemma tail_mono (k m : ℕ) : StrictMono (tail (m := m) k) :=
  fun _ _ h => (Fin.natAdd_lt_natAdd_iff _).mpr h

omit [FiniteDirect.Regularity] in
lemma head_lt_tail (i : IX k) (j : IX m) : head m i < tail k j :=
  Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right (k+1) j.val)

omit [FiniteDirect.Regularity] in
@[elab_as_elim]
lemma split {P : IX (dim k m) → Prop} (i : IX (dim k m))
    (h : ∀ i, P (head m i)) (g : ∀ j, P (tail k j)) : P i :=
  Fin.addCases (m := k+1) (n := m+1) h g i

def join (u : I) (t : S k) (w : S m) : S (dim k m) where
  val := Fin.append (m := k+1) (n := m+1) (fun i => (1-u.val) * t.val i) (fun j => u.val * w.val j)
  property := by
    constructor
    · intro i
      refine split (k:=k) (m:=m) i ?_ ?_
      · intro l
        unfold head
        rw [Fin.append_left]
        exact mul_nonneg (sub_nonneg.mpr u.property.2) (t.property.1 l)
      · intro j
        unfold tail
        rw [Fin.append_right]
        exact mul_nonneg u.property.1 (w.property.1 j)
    · refine (Fin.sum_univ_add (a:=k+1) (b:=m+1) _).trans ?_
      simp only [Fin.append_left,Fin.append_right,← Finset.mul_sum,t.property.2,
        w.property.2,mul_one,sub_add_cancel]

omit [FiniteDirect.Regularity] in
@[simp] lemma join_head (u : I) (t : S k) (w : S m) (i : IX k) :
    (join u t w).val (head m i) = (1-u.val) * t.val i := by simp [join,head]

omit [FiniteDirect.Regularity] in
@[simp] lemma join_tail (u : I) (t : S k) (w : S m) (j : IX m) :
    (join u t w).val (tail k j) = u.val * w.val j := by simp [join,tail]

omit [FiniteDirect.Regularity] in
lemma continuous_join {X : Type} [TopologicalSpace X]
    {u : X → I} {t : X → S k} {w : X → S m} (hu : Continuous u)
    (ht : Continuous t) (hw : Continuous w) :
    Continuous (fun x => join (u x) (t x) (w x)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  change Continuous (fun x => (join (u x) (t x) (w x)).val i)
  refine split (k:=k) (m:=m) i ?_ ?_
  · intro j
    simp only [join_head]
    exact (continuous_const.sub hu.subtype_val).mul ((continuous_apply j).comp ht.subtype_val)
  · intro j
    simp only [join_tail]
    exact hu.subtype_val.mul ((continuous_apply j).comp hw.subtype_val)

/-- Extend an old reindexing by the identity on the second block. -/
def extend (m : ℕ) (f : IX k → IX l) : IX (dim k m) → IX (dim l m) :=
  Fin.append (m := k+1) (n := m+1) (fun i => head m (f i)) (tail l)

omit [FiniteDirect.Regularity] in
@[simp] lemma extend_head (f : IX k → IX l) (i : IX k) :
    extend m f (head m i) = head m (f i) := by simp [extend,head]

omit [FiniteDirect.Regularity] in
@[simp] lemma extend_tail (f : IX k → IX l) (j : IX m) :
    extend m f (tail k j) = tail l j := by simp [extend,tail]

omit [FiniteDirect.Regularity] in
lemma extend_mono {f : IX k → IX l} (hf : StrictMono f) (m : ℕ) :
    StrictMono (extend m f) := by
  intro i j
  refine split (k:=k) (m:=m) i ?_ ?_
  · intro a
    refine split (k:=k) (m:=m) j ?_ ?_
    · intro b e
      rw [extend_head,extend_head]
      exact head_mono l m (hf ((head_mono k m).lt_iff_lt.mp e))
    · intro b _
      rw [extend_head,extend_tail]
      exact head_lt_tail _ _
  · intro a
    refine split (k:=k) (m:=m) j ?_ ?_
    · intro b e
      exact ((head_lt_tail b a).not_gt e).elim
    · intro b e
      rw [extend_tail,extend_tail]
      exact tail_mono l m ((tail_mono k m).lt_iff_lt.mp e)

end FiniteOrderTools.FiniteGerms.ReadCut
