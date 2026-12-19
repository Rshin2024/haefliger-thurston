import PairedPrevious

/-! Pay for one normalization edge and the whole positive-coefficient
correction. Its cost uses only the local width. -/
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

open Bridge.Scale
variable {R : Scale G} {S : Tags I} {V : Tags J} {τ : I → Bool}
    {t s : Pin I G}

variable {P Q : Palette I G} {α : Mark Y} {A : Contraction α} {F : Link I J G}
    {W : Total I J G}

variable {T : Set I} {B : Finset (G × G)} {U : Net G}
   (pr : R.Rows S h (fun _ => false) X.row p 0) (room : R.Room p)
   (step : Step X P Q) (permit : Permitted P R S)
   (agree : Matched h l F n Q) (ready : Ready X A F n)
   (bound : Bound R S V h l F Q n k)

variable (localB : R.Local A V p) (fine : WalkFine R)


include step permit room bound in
lemma corner_bound (ti : i ∈ P.tag) (a : P.inside v) (d : h i+v.length=n+1)
    (e : n < p) : R.Big S V h l (k+1) (n+1) (corner F P.P.f i v) := by
  by_cases z : v=[]
  · subst v; simp only [corner,List.dropLast_nil,normal,Refinement.Tuples.normalize,
      List.map_nil,at_empty,map_zero]; exact Terms.empty
  have u : P.inside v.dropLast := fun _ w => a _ (List.mem_of_mem_dropLast w)
  have w := List.length_pos_iff.mpr z
  have b := bound.cost _ (step.old ti) _ (step.face_list u).1 (normal_last _)
    (by rw [normal_length,List.length_dropLast];omega)
  exact act_fine b ((alone (permit.begins _ u)).inc (Nat.zero_le k)) room e

def lowerCost (p k : ℕ) := (k+8+expense p+3)+1

include pr room step permit ready bound localB

lemma residual_bound (ti : i ∈ P.tag) (a : P.inside v) (e : last v=1)
    (d : h i+v.length=n+1) (c : n < p) :
    R.Big S V h l (lowerCost p k) n (residual X A F P.P.f i v) := by
  have f := aim_bound pr room step permit ready bound ti a e d c.le
  have b := aim_bound pr room step permit ready bound ti (P.mapped a).2.1
    (P.P.last_one e) (by rw [List.length_map,d]) c.le
  have g := (localB.bulk_rows room pr).many_d (change X A).bulk.small
    (corner_bound room step permit bound ti a d c) room c
  rw [residual,map_sub,lowerCost]
  exact ((f.sub b).inc (by omega)).sub (g.inc (by omega))

def formulaCost (p k : ℕ) :=
  lowerCost p k + solvePrice p + (expense p+6)*p + 3

include fine agree

lemma formula_bound (ti : i ∈ P.tag) (a : P.inside v) (e : last v=1)
    (d : h i+v.length=n+1) (c : n < p) :
    R.Big S V h l (formulaCost p k) (n+1) (formula X A n F P.P.f i v) := by
  have f := aim_bound pr room step permit ready bound ti (P.mapped a).2.1
    (P.P.last_one e) (by rw [List.length_map,d]) c.le
  have y := localB.solve_bound room pr f c (Nat.succ_le_succ c.le)
  have t := corner_bound room step permit bound ti a d c
  have u := residual_bound pr room step permit ready bound localB ti a e d c
  have v' := horizontal_bound (X:=bulk X A) (localB.bulk_rows room pr) room fine c u n
  rw [formula,improve_exact _ _ (ready.residual_gr _ d)
    (residual_low step ready agree ti a e d) (ready.residual_cycle _ d)]
  have l₀ := Nat.mul_le_mul_left (expense p+6) c.le
  let q := lowerCost p k + solvePrice p + (expense p+6)*p
  have j := (y.add (t.inc (by omega))).inc
    (show k+7+solvePrice p+1 ≤ q+2 by unfold q lowerCost;omega)
  exact j.add (v'.inc (by unfold q;omega))

end HaefligerThurston.Wall.Tuples.Paired
