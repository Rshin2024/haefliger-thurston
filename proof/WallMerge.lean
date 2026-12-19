import WallGrid

/-! The signed tensor inclusion and the Alexander–Whitney extension of
any bilinear map on the two modules. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Tensor
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {F G I J : Type} {n m k p : ℕ}
    {V : Type} [AddCommGroup V] {h : I → ℕ} {l : J → ℕ}


abbrev Col (I G : Type) := I →₀ Normal G

def turn (F : Type) (j : ℕ) := collect (fun r => sign (Normal F) (j*r))

lemma turn_val {a : Normal F} (e : a ∈ level F n) (j : ℕ) :
    turn F j a = sign _ (j*n) a := collect_degree _ e

lemma turn_twice (j : ℕ) (a : Normal F) : turn F j (turn F j a) = a := by
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => rw [map_neg,map_neg,ih]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik]
  | init x xs => rw [turn_val (gen_degree x xs),sign_natural,
      turn_val (gen_degree x xs),sign_twice]

def merge (l : J → ℕ) : Col I F →+ Col J G →+ Col (I × J) (F × G) :=
  grid fun i j => combine (pair.comp (turn F (l j))) (singleAddHom (i,j))

lemma merge_single (l : J → ℕ) (i : I) (j : J) (a : Normal F) (b : Normal G) :
    merge l (single i a) (single j b) = single (i,j) (pair (turn F (l j) a) b) := by
  rw [merge,grid_single]
  rfl

lemma merge_atom (l : J → ℕ) (i : I) (j : J) {a : Normal F} (e : a ∈ level F n)
    (b : Normal G) :
    merge l (single i a) (single j b) = sign _ (l j*n) (single (i,j) (pair a b)) := by
  rw [merge_single,turn_val e,signed_first]
  exact sign_natural _ (singleAddHom _) _

def decodeAt (l : J → ℕ) (f : Col I F →+ Col J G →+ V) (i : I) (j : J) : Bil F G V where
  toFun a := (f (single i (turn F (l j) a))).comp (singleAddHom j)
  map_zero' := by ext;simp
  map_add' a b := by ext;simp

def decode (l : J → ℕ) (f : Col I F →+ Col J G →+ V) : Col (I × J) (F × G) →+ V :=
  liftAddHom (fun t => aw (decodeAt l f t.1 t.2))

lemma decode_single (l : J → ℕ) (f : Col I F →+ Col J G →+ V) (i : I) (j : J)
    (a : Normal F) (b : Normal G) :
    decode l f (single (i,j) (pair a b)) = f (single i (turn F (l j) a)) (single j b) := by
  rw [decode,liftAddHom_apply_single,retract];rfl

theorem decode_merge (l : J → ℕ) (f : Col I F →+ Col J G →+ V)
    (x : Col I F) (y : Col J G) : decode l f (merge l x y) = f x y := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i a x _ _ ih =>
    rw [map_add,AddMonoidHom.add_apply,map_add,ih,map_add,AddMonoidHom.add_apply]
    congr 1
    clear ih
    induction y using Finsupp.induction with
    | zero => simp
    | single_add j b _ _ _ ik => rw [map_add,map_add,ik,map_add,merge_single,decode_single,turn_twice]

end HaefligerThurston.Wall.Tuples.Tensor
