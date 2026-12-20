import BridgeLevels

/-! The resulting acyclic graded extension. It admits controlled
primitives by the same finite descent on every specified cycle. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

namespace Acyclic
variable (L : Acyclic Y)

variable {g : I × J → Col (I × J) G}

variable (X : Matrix (shape G) h) {j : J} (e : l j = 0)

def whole {j : J} (e : l j=0) : Matrix (shape G) (ht h l) where
  row a := L.layers X j (ht h l a+1) a
  small a := (L.correct X e _).1.dec a
  homogeneous a := (L.correct X e _).1.wt a
  flat a := by
    have u := (L.correct X e (ht h l a+1)).1
    refine (total_same _ (h:=ht h l) (g':=L.layers X j (ht h l a+1)) ?_
      (low_mono (Nat.le_succ _) (u.dec a))).trans (u.sq a (Nat.lt_succ_self _))
    intro t p
    exact (L.stable X (Nat.lt_succ_self _) (Nat.succ_le_of_lt p)).symm

theorem whole_valid (r : ℕ) : Valid Y h (L.whole X e).row r where
  dec := (L.whole X e).small
  wt := (L.whole X e).homogeneous
  prior i := (L.correct X e _).1.prior i
  sq := (L.whole X e).flat_all r

theorem whole_keeps : Keeps j X (L.whole X e).row :=
  fun i => (L.correct X e _).2 i

lemma whole_commutes (x : Col I G) :
    (L.whole X e).d (insertAt j x) = insertAt j (X.d x) :=
  (L.whole_keeps X e).commutes e x

def primitive (m : ℕ) := L.repair h (L.whole X e).row m

lemma primitive_gr (u : z ∈ graded (shape G) (ht h l) n) (m : ℕ) :
    L.primitive X e m z ∈ graded (shape G) (ht h l) (n+1) :=
  L.repair_grade (L.whole X e).small (L.whole X e).homogeneous u _

lemma primitive_old (u : z ∈ low (Normal G) (old h) r) (m : ℕ) :
    L.primitive X e m z ∈ low (Normal G) (old h) r :=
  L.repair_old (L.whole_valid X e 0).prior u _

theorem solution (a : z ∈ graded (shape G) (ht h l) n)
    (v : z ∈ low (Normal G) (old h) m) (w : (L.whole X e).d z = 0) :
    (L.whole X e).d (L.primitive X e m z) = z :=
  L.fill (L.whole_valid X e (n+2)) a (Nat.lt_succ_self _) v w

end Acyclic
end HaefligerThurston.Wall.Tuples.Bridge
