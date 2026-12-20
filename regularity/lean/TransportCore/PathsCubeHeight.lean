import TransportCore.PathsCubeLayer

/-!
# Layered filling in the ordinary tuple complex

Place each signed top layer at its own height and compare its
boundary to height zero by one prism, after cancellation in the
cubical boundary. The result has the prescribed original boundary.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Finsupp Refinement Refinement.Tuples

variable {X Y : Type} {n M B : ℕ} {u : Grid n ℤ}

def flat (y : Y) := send (fun _ : Y => y)

lemma vertex_map (f : X → Y) (x : X) :
    (reindex f).comp (vertex x) = vertex (f x) := by
  apply AddMonoidHom.ext
  intro m
  change reindex f (m • word [x]) = m • word [f x]
  rw [map_zsmul,reindex_word];rfl

lemma vertex_chain (y : Y) (z : ℤ) : ordinary _ (vertex y z) = vertex y ((0 : ℤ →+ ℤ) z) := by
  change ordinary _ (z • word [y]) = vertex y 0
  rw [map_zsmul,ordinary_point,smul_zero,map_zero]

lemma draw_vertex (y : Y) (u : Grid n ℤ) :
    ordinary _ (draw (vertex y) n u) = draw (vertex y) n (diff 0 n u) :=
  draw_chain 0 (vertex y) (vertex_chain y) u

lemma draw_flat (y w : Y) (u : Grid n ℤ) :
    reindex (flat y) (draw (vertex w) n u) = draw (vertex y) n u := by
  rw [flat,draw_send,vertex_map]

def cap (y w : Y) (u : Grid n ℤ) :=
  draw (vertex w) n u + prismRaw id (flat y) (draw (vertex w) n (diff 0 n u))

lemma cap_boundary (y w : Y) (u : Grid n ℤ) :
    ordinary _ (cap y w u) = draw (vertex y) n (diff 0 n u) := by
  rw [cap,map_add,draw_vertex,eq_sub_of_add_eq (ordinary_prism _ _ _),
    draw_vertex,diff_square _ (by simp),map_zero,map_zero,draw_flat,reindex_id]
  abel

def stack (y : Y) (tag : ℤ → Y) (B : ℕ) (u : Grid n ℤ) :=
  ∑ t ∈ heights B, cap y (tag t) (layer t u)

lemma stack_boundary (y : Y) (tag : ℤ → Y) (h : ∀ c, (u c).natAbs ≤ B) :
    ordinary _ (stack y tag B u) = draw (vertex y) n (diff 0 n u) := by
  rw [stack,map_sum]
  simp only [cap_boundary,← map_sum,layers h]

variable (p : X → ℕ) (y : Y) (f : X → Y) (tag : ℤ → Y)

def fill (n B : ℕ) (z : Raw X) :=
  compare p y f (n+1) z + stack y tag B (drag (collapse p (n+1) z))

theorem fill_boundary {z : Raw X} (e : emptyWeight X z = 0) (a : boundary X z = 0)
    (b : collapse p (n+1) z ∈ Box (n+1) n M ℤ)
    (h : ∀ c, (drag (collapse p (n+1) z) c).natAbs ≤ B) :
    ordinary _ (fill p y f tag n B z) = reindex (send f ∘ origin (n+1)) z := by
  have m : aug X z = 0 := by rw [aug_val,a,map_zero]
  have o : ordinary X z = 0 := by rw [ordinary_val,m,zero_smul,sub_zero,a]
  have d : diff 0 (n+1) (collapse p (n+1) z) = 0 := by rw [collapse_chain,o,map_zero]
  rw [fill,map_add,compare_boundary p y f _ e a,stack_boundary y tag h,drag_fills b
    ((mass_collapse p _ _).trans m) d,sub_add_cancel]

end FiniteOrderTools.Paths.Cube
