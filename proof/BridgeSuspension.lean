import BridgeComparison

/-! A mapping cone as a free module with one unsuspended generator
and a copy of the original basis suspended by one degree. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor
variable {G I J : Type} [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G}

variable {w : Col (Option I) G} {v : Normal G}


def rank (h : I → ℕ) : Option I → ℕ
  | none => 0
  | some i => h i+1

def ground (I : Type) : Normal G →+ Col (Option I) G := singleAddHom none

def suspend : Col I G →+ Col (Option I) G :=
  liftAddHom (fun i => singleAddHom (some i))

lemma ground_val (I : Type) (u : Normal G) : ground I u = single none u := rfl

lemma suspend_val (i : I) (u : Normal G) : suspend (single i u) = single (some i) u :=
  liftAddHom_apply_single _ _ _

lemma act_ground (I : Type) (a v : Normal G) :
    Wall.act v (ground I a) = ground I (a*v) := act_single _ _ _

lemma act_suspend (v : Normal G) (x : Col I G) :
    Wall.act v (suspend x) = suspend (Wall.act v x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i a _ _ _ ih =>
    rw [map_add,map_add,ih,map_add (Wall.act v),map_add suspend,suspend_val,
      act_single,act_single,suspend_val]

lemma ground_grade (h : I → ℕ) (u : v ∈ level G n) :
    ground I v ∈ graded (shape G) (rank h) n :=
  single_degree _ _ (Nat.zero_add n) u

lemma suspend_grade (e : x ∈ graded (shape G) h n) :
    suspend x ∈ graded (shape G) (rank h) (n+1) := by
  apply column_mem
  intro i hi
  obtain ⟨t,a⟩ := degree_entry e i hi
  rw [suspend_val]
  exact single_degree _ _ (by rw [rank];omega) a

lemma split {V : Type} [AddCommGroup V] {f g : Col (Option I) G →+ V}
    (v : ∀ y, f (ground I y) = g (ground I y))
    (t : ∀ x, f (suspend x) = g (suspend x)) (w : Col (Option I) G) :
    f w = g w := by
  apply column_eq
  intro j _
  cases j with
  | none => exact v _
  | some i => rw [←suspend_val];exact t _

def together {V : Type} [AddCommGroup V] (a : Normal G →+ V) (c : Col I G →+ V) :
    Col (Option I) G →+ V :=
  liftAddHom (fun j => match j with
    | none => a
    | some i => c.comp (singleAddHom i))

lemma at_ground {V : Type} [AddCommGroup V] (a : Normal G →+ V) (c : Col I G →+ V)
    (z : Normal G) : together a c (ground I z) = a z := liftAddHom_apply_single _ _ _

lemma at_susp {V : Type} [AddCommGroup V] (a : Normal G →+ V) (c : Col I G →+ V)
    (x : Col I G) : together a c (suspend x) = c x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i v _ _ _ ih =>
    rw [map_add,map_add,ih,map_add,suspend_val,together,liftAddHom_apply_single];rfl

end HaefligerThurston.Wall.Tuples.Bridge
