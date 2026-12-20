import TransportCore.PathsCubeReal

/-!
# Comparison with the integer grid

Project each residual simplex along a new final axis and telescope
the homotopies. A final cone on the residual tuple remembers only
its augmentation. No normalization of repeated entries is used.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Finsupp Refinement Refinement.Tuples

variable {A B X Y : Type} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

lemma plain_comp (f : B →+ Raw X) (g : A →+ B) (u : Grid n A) :
    plain (f.comp g) n u = plain f n (plain g n u) := by
  apply each_eq _ ((plain f _).comp (plain g _))
  intro c _
  rw [AddMonoidHom.comp_apply,plain_single,plain_single,plain_single];rfl

lemma plain_vertex (f : A →+ B) (i : ℕ) (z : A) :
    plain f 1 (atVertex i z) = atVertex i (f z) := plain_single _ _ _

lemma plain_edge (f : A →+ B) (i : ℕ) (z : A) :
    plain f 1 (atEdge i z) = atEdge i (f z) := plain_single _ _ _

lemma plain_segment (f : A →+ B) (i : ℕ) (z : A) :
    plain f 1 (segment i z) = segment i (f z) := by
  rw [segment_sum,segment_sum,map_sum];exact Finset.sum_congr rfl fun _ _ => plain_edge _ _ _

variable (p : X → ℕ)

lemma erase_axis (z : Raw X) : plain (eraseEmpty X) 1 (axis p z) = axis p (eraseEmpty X z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | neg _ h => simp only [map_neg,h]
  | of l =>
    change plain _ _ (axis p (word l)) = axis p (eraseEmpty X (word l))
    rcases l with _|⟨x,_|⟨y,xs⟩⟩
    · rw [axis_empty,plain_vertex,eraseEmpty_nil,map_zero,map_zero]
    · rw [eraseEmpty_cons,axis_point,plain_vertex,eraseEmpty_cons]
    · rw [eraseEmpty_cons,axis_step,map_add,map_sub,plain_vertex,plain_segment,plain_segment,
        eraseEmpty_cons,eraseEmpty_cons]

lemma erase_append (u : Grid n (Raw X)) :
    plain (eraseEmpty X) (n+1) (append false (axis p) n u) =
      append false (axis p) n (plain (eraseEmpty X) n u) := by
  induction u using Cube.induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | base z => rw [append_base,plain_single,append_base,erase_axis]
  | point i v ih => rw [append_H,plain_H,plain_H,append_H,ih]
  | edge i v ih => rw [append_V,plain_V,plain_V,append_V,ih]

lemma erase_project (n : ℕ) (z : Raw X) :
    plain (eraseEmpty X) n (project p n z) = project p n (eraseEmpty X z) := by
  induction n with
  | zero => rw [project_zero,plain_single,project_zero]
  | succ n ih => rw [project_next,erase_append,ih,project_next]

def bridge : (n : ℕ) → Raw X →+ Raw (Node X)
  | 0 => 0
  | n+1 => (render (n+1)).comp ((append true (sweep p) n).comp (project p n)) +
      (reindex pad).comp (bridge n)

lemma bridge_next (n : ℕ) (z : Raw X) :
    bridge p (n+1) z = render (n+1) (append true (sweep p) n (project p n z)) +
      reindex pad (bridge p n z) := rfl

lemma bridge_homotopy (n : ℕ) (z : Raw X) :
    ordinary _ (bridge p n z) + bridge p n (ordinary X z) =
      render n (project p n z) - reindex (origin n) z := by
  induction n with
  | zero =>
    rw [project_zero,render,draw_base,AddMonoidHom.id_apply,
      show (origin 0 : X → Node X) = start from rfl,sub_self,bridge]
    simp
  | succ n ih =>
    rw [bridge_next,bridge_next,map_add,render_chain,ordinary_reindex,add_add_add_comm,
      ← map_add,← map_add,project_homotopy,ih,map_sub,map_sub,render_pad,reindex_comp,
      pad_origin]
    abel

def collapse (n : ℕ) := (plain (aug X) n).comp (project p n)

lemma collapse_chain (n : ℕ) (z : Raw X) :
    diff 0 n (collapse p n z) = collapse p n (ordinary X z) := by
  rw [collapse,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    plain_chain (ordinary X) (0 : ℤ →+ ℤ) (aug X) (fun x => (aug_ordinary x).symm),project_chain]

variable (y : Y) (f : X → Y)

def drop (n : ℕ) : Raw X →+ Raw (Node Y) :=
  (render n).comp ((odd (gather y f) n).comp (project p n))

lemma drop_val (n : ℕ) (z : Raw X) :
    drop p y f n z = render n (odd (gather y f) n (project p n z)) := rfl

lemma drop_homotopy (n : ℕ) (z : Raw X) (e : emptyWeight X z = 0) :
    ordinary _ (drop p y f n z) + drop p y f n (ordinary X z) =
      reindex (send f) (render n (project p n z)) - draw (vertex y) n (collapse p n z) := by
  rw [drop_val,drop_val,render_chain,← project_chain,← map_add,
    odd_homotopy (ordinary X) (ordinary Y) _ _ _ (gather_homotopy y f),map_sub,
    plain_comp,plain_comp,erase_project,eraseEmpty_apply,e,zero_smul,sub_zero,render_natural,
    collapse,AddMonoidHom.comp_apply]
  congr 1
  rw [render,draw_plain];rfl

def compare (n : ℕ) := drop p y f n - (reindex (send f)).comp (bridge p n)

lemma compare_boundary (n : ℕ) {z : Raw X} (e : emptyWeight X z = 0) (a : boundary X z = 0) :
    ordinary _ (compare p y f n z) =
      reindex (send f ∘ origin n) z - draw (vertex y) n (collapse p n z) := by
  have hz : ordinary X z = 0 := by rw [ordinary_val,aug_val,a,map_zero,zero_smul,sub_zero]
  have h := bridge_homotopy p n z
  rw [hz,map_zero,add_zero] at h
  have k := drop_homotopy p y f n z e
  rw [hz,map_zero,add_zero] at k
  rw [compare,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,map_sub,k,ordinary_reindex,h,
    map_sub,reindex_comp];abel

end FiniteOrderTools.Paths.Cube
