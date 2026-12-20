import FiniteDirect.AffinePlotCut
import FiniteDirect.AffinePlotSimplex

/-!
# Midpoint subdivision in all degrees

The staircase is taken on the two factors of the diagonal. A single
step of subdivision sends each product vertex to the midpoint of its
two entries. All operators act on the raw, augmented integral chains.
-/
noncomputable section
namespace FiniteOrderTools.AffinePlot.Stairs
open Refinement Refinement.Tuples

variable {X Y : Type} {m n : ℕ}

def liftEmpty (X Y : Type) : Raw X →+ Raw Y :=
  FreeAbelianGroup.lift (fun l => if l = [] then word [] else 0)

@[simp] lemma liftEmpty_nil : liftEmpty X Y (word []) = word [] := by
  rw [liftEmpty,word,FreeAbelianGroup.lift_apply_of,ite_eq_left rfl]

@[simp] lemma liftEmpty_cons (x : X) (xs : List X) : liftEmpty X Y (word (x::xs)) = 0 := by
  rw [liftEmpty,word,FreeAbelianGroup.lift_apply_of,ite_eq_right (List.cons_ne_nil _ _)]

lemma liftEmpty_prepend (x : X) (z : Raw X) : liftEmpty X Y (prepend x z) = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of l => change liftEmpty X Y (prepend x (word l)) = _; simp
  | neg _ ih => simp only [map_neg,ih,neg_zero]
  | add _ _ ih ik => simp only [map_add,ih,ik,add_zero]

lemma liftEmpty_faces (l : List X) : liftEmpty X (X × X) (faces l) = tip [] l := by
  cases l with
  | nil => simp [tip]
  | cons x xs =>
    rw [faces_cons,map_sub,liftEmpty_prepend,sub_zero]
    cases xs
    · exact liftEmpty_nil
    · exact liftEmpty_cons _ _

def divide (X : Type) : Raw X →+ Raw (X × X) := back [] + liftEmpty X (X × X)

@[simp] lemma divide_nil : divide X (word []) = word [] := by
  simp [divide,cuts]

lemma divide_cons (x : X) (xs : List X) : divide X (word (x::xs)) = cuts [] (x::xs) := by
  simp [divide]

lemma divide_boundary (z : Raw X) : boundary _ (divide X z) = divide X (boundary _ z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change boundary _ (divide X (word l)) = divide X (boundary _ (word l))
    cases l with
    | nil => simp
    | cons x xs =>
      rw [divide_cons,cuts_boundary,boundary_word,divide,AddMonoidHom.add_apply,liftEmpty_faces]
      simp

lemma cuts_map (f : X → Y) (u l : List X) :
    reindex (Prod.map f f) (cuts u l) = cuts (u.map f) (l.map f) := by
  induction l generalizing u with
  | nil => simp [cuts]
  | cons x xs ih =>
    rw [cuts,map_add,reindex_shuffle,ih,List.map_cons,cuts,List.map_append,List.map_singleton]

lemma divide_map (f : X → Y) (z : Raw X) :
    reindex (Prod.map f f) (divide X z) = divide Y (reindex f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change reindex _ (divide X (word l)) = divide Y (reindex f (word l))
    cases l with
    | nil => simp
    | cons x xs => rw [divide_cons,cuts_map,reindex_word,List.map_cons,divide_cons,List.map_nil]

def middle (p : Point n × Point n) := midpoint p.1 p.2

def step (n : ℕ) : Raw (Point n) →+ Raw (Point n) :=
  (reindex middle).comp (divide _)

lemma step_nil : step n (word []) = word [] := by simp [step]

lemma step_boundary (z : Raw (Point n)) : boundary _ (step n z) = step n (boundary _ z) := by
  rw [step,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,← reindex_boundary,divide_boundary]

lemma step_affine (v : Fin (m+1) → Point n) (z : Raw (Point m)) :
    reindex (bary v) (step m z) = step n (reindex (bary v) z) := by
  have e : bary v ∘ middle = middle ∘ Prod.map (bary v) (bary v) := by
    funext p
    exact bary_midpoint v p.1 p.2
  rw [step,step,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,reindex_comp,e,
    ← reindex_comp,divide_map]

def mesh (n : ℕ) : ℕ → Raw (Point n) →+ Raw (Point n)
  | 0 => AddMonoidHom.id _
  | k+1 => (step n).comp (mesh n k)

@[simp] lemma mesh_zero (z : Raw (Point n)) : mesh n 0 z = z := rfl
lemma mesh_succ (k : ℕ) (z : Raw (Point n)) : mesh n (k+1) z = step n (mesh n k z) := rfl

lemma mesh_nil (k : ℕ) : mesh n k (word []) = word [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mesh_succ,ih,step_nil]

lemma mesh_boundary (k : ℕ) (z : Raw (Point n)) :
    boundary _ (mesh n k z) = mesh n k (boundary _ z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mesh_succ,step_boundary,ih,mesh_succ]

lemma mesh_affine (v : Fin (m+1) → Point n) (k : ℕ) (z : Raw (Point m)) :
    reindex (bary v) (mesh m k z) = mesh n k (reindex (bary v) z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mesh_succ,step_affine,ih,mesh_succ]

end FiniteOrderTools.AffinePlot.Stairs
