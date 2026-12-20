import PairedRight

/-! Landing in the total cone unifies the chain lifting equation
and the comparison homotopy equation. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge

open Coords
open scoped Classical
variable {i : I} {v u : List G} {a b : G}

abbrev Total (I J G : Type) := Col (I × Option J) G
abbrev Link (I J G : Type) := Col I G →+ Total I J G


variable {α : Mark Y} (A : Contraction α)

def totalHeight (h : I → ℕ) (l : J → ℕ) := ht h (Bridge.rank l)

abbrev bulk (X : Matrix (shape G) h) {Y : Matrix (shape G) l} {α : Mark Y}
    (A : Contraction α) := (change X A).bulk

lemma frozen (X : Matrix (shape G) h) : Protected (old h) (bulk X A) := by
  intro k x v
  exact run_old ((localData A).whole_valid X (j:=none) rfl 0).prior v

def vertical (X : Matrix (shape G) h) (n : ℕ) :=
  (localData A).primitive X (j:=none) rfl (n+1)

variable (X : Matrix (shape G) h) {w : Total I J G}

lemma vertical_zero (n : ℕ) : vertical A X n 0 = 0 := Acyclic.repair_zero .. 

lemma vertical_grade (a : w ∈ graded (shape G) (totalHeight h l) n) :
    vertical A X n w ∈ graded (shape G) (totalHeight h l) (n+1) :=
  (localData A).primitive_gr X rfl a _

lemma vertical_protected (n : ℕ) (a : w ∈ low (Normal G) (old h) k) :
    vertical A X n w ∈ low (Normal G) (old h) k :=
  (localData A).primitive_old X rfl a _

lemma vertical_fill (a : w ∈ graded (shape G) (totalHeight h l) n) (c : (bulk X A).d w = 0) :
    (bulk X A).d (vertical A X n w) = w :=
  (localData A).solution X rfl a (source_depth a) c

def aim (J : Type) (F : Link I J G) : Link I J G := prior J - F.comp X.d

lemma aim_val (F : Link I J G) (x : Col I G) :
    aim X J F x = prior J x - F (X.d x) := rfl

lemma aim_shift {F : Link I J G} (e : Right F) (g : G) (x : Col I G) :
    aim X J F (shift g x) = shift g (aim X J F x) := by
  rw [aim_val,Acyclic.shift_all,e,aim_val,map_sub]
  congr 1
  exact insert_act none x (simplex [g])

end HaefligerThurston.Wall.Tuples.Paired
