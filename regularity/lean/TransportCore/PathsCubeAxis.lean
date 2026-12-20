import TransportCore.PathsCubeRaw

/-!
# One axis of the projection

A vertex labeled x is moved from 0 to x along unit intervals.
The transferred map has just two parts, the static copy at the
first vertex and an edge interval times the residual tail.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Finsupp Refinement Refinement.Tuples

variable {A X : Type} [AddCommGroup A] {n : ℕ}

def atVertex (i : ℕ) : A →+ Grid 1 A := singleAddHom (.point i .unit)
def atEdge (i : ℕ) : A →+ Grid 1 A := singleAddHom (.edge i .unit)
def segment (i : ℕ) : A →+ Grid 1 A := ∑ k ∈ Finset.range i, atEdge k

lemma vertex_value (i : ℕ) (z : A) :
    atVertex i z = H i (single .unit z) := (H_one _ _ _).symm

lemma edge_value (i : ℕ) (z : A) :
    atEdge i z = V i (single .unit z) := (V_one _ _ _).symm

lemma segment_succ (i : ℕ) (z : A) :
    segment (i+1) z = segment i z + atEdge i z := by
  rw [segment,Finset.sum_range_succ,AddMonoidHom.add_apply];rfl

lemma segment_sum (i : ℕ) (z : A) :
    segment i z = ∑ k ∈ Finset.range i, atEdge k z := by
  induction i with
  | zero => simp [segment]
  | succ n ih => rw [segment_succ,ih,Finset.sum_range_succ]

lemma diff_vertex (d : A →+ A) (i : ℕ) (z : A) :
    diff d 1 (atVertex i z) = atVertex i (d z) := by
  rw [vertex_value,diff_H,diff_one,vertex_value]

lemma diff_edge (d : A →+ A) (i : ℕ) (z : A) :
    diff d 1 (atEdge i z) = atVertex (i+1) z - atVertex i z - atEdge i (d z) := by
  rw [edge_value,diff_V,diff_one,vertex_value,vertex_value,edge_value]

lemma diff_segment (d : A →+ A) (i : ℕ) (z : A) :
    diff d 1 (segment i z) = atVertex i z - atVertex 0 z - segment i (d z) := by
  induction i with
  | zero => simp [segment]
  | succ i ih => rw [segment_succ,map_add,ih,diff_edge,segment_succ];abel

variable (p : X → ℕ)

def sweep : Raw X →+ Grid 1 (Raw X) :=
  FreeAbelianGroup.lift fun l => match l with
    | [] => 0
    | x::xs => segment (p x) (word (x::xs))

def axis : Raw X →+ Grid 1 (Raw X) :=
  atVertex 0 + ((diff (ordinary X) 1).comp (sweep p) + (sweep p).comp (ordinary X))

lemma sweep_empty : sweep p (word []) = 0 := FreeAbelianGroup.lift_apply_of _ _
lemma sweep_step (x : X) (xs : List X) :
    sweep p (word (x::xs)) = segment (p x) (word (x::xs)) := FreeAbelianGroup.lift_apply_of _ _

lemma sweep_prepend (x : X) (z : Raw X) :
    sweep p (prepend x z) = segment (p x) (prepend x z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | neg _ h => simp only [map_neg,h]
  | of xs =>
    change sweep p (prepend x (word xs)) = segment _ (prepend x (word xs))
    rw [prepend_word,sweep_step]

lemma axis_val (z : Raw X) : axis p z =
    atVertex 0 z + (diff (ordinary X) 1 (sweep p z) + sweep p (ordinary X z)) := rfl

lemma sweep_homotopy (z : Raw X) :
    diff (ordinary X) 1 (sweep p z) + sweep p (ordinary X z) = axis p z - atVertex 0 z := by
  rw [axis_val];abel

lemma axis_chain (z : Raw X) : diff (ordinary X) 1 (axis p z) = axis p (ordinary X z) := by
  rw [axis_val,axis_val,map_add,diff_vertex,map_add,diff_square _ ordinary_sq,ordinary_sq,
    map_zero,add_zero,zero_add]

lemma axis_empty : axis p (word []) = atVertex 0 (word []) := by
  rw [axis_val,sweep_empty,ordinary_empty,map_zero,map_zero,zero_add,add_zero]

lemma axis_point (x : X) : axis p (word [x]) = atVertex (p x) (word [x]) := by
  rw [axis_val,sweep_step,diff_segment,ordinary_point,map_zero,map_zero];abel

lemma axis_step (x y : X) (xs : List X) :
    axis p (word (x::y::xs)) = atVertex (p x) (word (x::y::xs)) +
      (segment (p y) (word (y::xs)) - segment (p x) (word (y::xs))) := by
  rw [axis_val,sweep_step,diff_segment,ordinary_higher,faces_cons,map_sub,map_sub,
    sweep_step,sweep_prepend];abel

def project : (n : ℕ) → Raw X →+ Grid n (Raw X)
  | 0 => singleAddHom .unit
  | n+1 => (append false (axis p) n).comp (project n)

lemma project_zero (z : Raw X) : project p 0 z = single .unit z := rfl

lemma project_next (n : ℕ) (z : Raw X) :
    project p (n+1) z = append false (axis p) n (project p n z) := rfl

lemma project_chain (n : ℕ) (z : Raw X) :
    diff (ordinary X) n (project p n z) = project p n (ordinary X z) := by
  induction n with
  | zero => rw [project_zero,project_zero,diff_one]
  | succ n ih => rw [project_next,append_chain _ _ _ (axis_chain p),ih,project_next]

lemma project_homotopy (n : ℕ) (z : Raw X) :
    diff (ordinary X) (n+1) (append true (sweep p) n (project p n z)) +
      append true (sweep p) n (project p n (ordinary X z)) =
        project p (n+1) z - append false (atVertex 0) n (project p n z) := by
  rw [← project_chain,append_homotopy _ _ _ _ _ (sweep_homotopy p),project_next]

end FiniteOrderTools.Paths.Cube
