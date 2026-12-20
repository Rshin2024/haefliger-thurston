import TransportCore.PathsCubeAxis

/-! Realization of cubical coefficients by ordinary ordered prisms. -/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Finsupp Refinement Refinement.Tuples Assembly.Prism

abbrev Node (X : Type) := List ℕ × X

variable {A B X Y : Type} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

def start (x : X) : Node X := ([],x)
def add (i : ℕ) (x : Node X) : Node X := (i::x.1,x.2)
def pad (x : Node X) : Node X := (x.1++[0],x.2)
def send (f : X → Y) (x : Node X) : Node Y := (x.1,f x.2)
def origin (n : ℕ) (x : X) : Node X := (List.replicate n 0,x)

def draw (f : A →+ Raw X) : (n : ℕ) → Grid n A →+ Raw (Node X)
  | 0 => liftAddHom fun _ => (reindex start).comp f
  | n+1 => split (fun i => (reindex (add i)).comp (draw f n))
    (fun i => (prismRaw (add i) (add (i+1))).comp (draw f n))

lemma draw_base (f : A →+ Raw X) (x : A) :
    draw f 0 (single .unit x) = reindex start (f x) := by rw [draw,liftAddHom_apply_single];rfl

lemma draw_H (f : A →+ Raw X) (i : ℕ) (u : Grid n A) :
    draw f (n+1) (H i u) = reindex (add i) (draw f n u) := by rw [draw,split_H];rfl

lemma draw_V (f : A →+ Raw X) (i : ℕ) (u : Grid n A) :
    draw f (n+1) (V i u) = prismRaw (add i) (add (i+1)) (draw f n u) := by
  rw [draw,split_V];rfl

lemma draw_chain (d : A →+ A) (f : A →+ Raw X)
    (a : ∀ x, ordinary X (f x) = f (d x)) (u : Grid n A) :
    ordinary _ (draw f n u) = draw f n (diff d n u) := by
  induction u using Cube.induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | base z => rw [draw_base,ordinary_reindex,diff_one,draw_base,a]
  | point i v ih => rw [draw_H,diff_H,draw_H,ordinary_reindex,ih]
  | edge i v ih =>
    rw [draw_V,eq_sub_of_add_eq (ordinary_prism _ _ _),diff_V,map_sub,map_sub,
      draw_H,draw_H,draw_V,ih]

lemma draw_plain (f : B →+ Raw X) (g : A →+ B) (u : Grid n A) :
    draw f n (plain g n u) = draw (f.comp g) n u := by
  induction u using Cube.induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | base z => rw [plain_single,draw_base,draw_base];rfl
  | point i v ih => rw [plain_H,draw_H,draw_H,ih]
  | edge i v ih => rw [plain_V,draw_V,draw_V,ih]

lemma draw_send (f : A →+ Raw X) (g : X → Y) (u : Grid n A) :
    reindex (send g) (draw f n u) = draw ((reindex g).comp f) n u := by
  induction u using Cube.induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | base z => rw [draw_base,draw_base,AddMonoidHom.comp_apply,reindex_comp,reindex_comp];rfl
  | point i v ih =>
    rw [draw_H,draw_H,← ih]
    apply reindex_compatible;intro;rfl
  | edge i v ih =>
    rw [draw_V,draw_V,← ih]
    apply prism_compatible <;> intro <;> rfl

lemma draw_pad (f : A →+ Raw X) (u : Grid n A) :
    draw f (n+1) (append false (atVertex 0) n u) = reindex pad (draw f n u) := by
  induction u using Cube.induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | base z =>
    rw [append_base,vertex_value,draw_H,draw_base,reindex_comp,reindex_comp];rfl
  | point i v ih =>
    rw [append_H,draw_H,draw_H,ih]
    symm;apply reindex_compatible;intro;rfl
  | edge i v ih =>
    rw [append_V,draw_V,draw_V,ih]
    symm;apply prism_compatible <;> intro <;> rfl

def render (n : ℕ) : Grid n (Raw X) →+ Raw (Node X) := draw (AddMonoidHom.id _) n

lemma render_chain (u : Grid n (Raw X)) :
    ordinary _ (render n u) = render n (diff (ordinary X) n u) :=
  draw_chain (ordinary X) (AddMonoidHom.id (Raw X)) (fun _ => rfl) u

lemma render_pad (u : Grid n (Raw X)) :
    render (n+1) (append false (atVertex 0) n u) = reindex pad (render n u) := draw_pad (AddMonoidHom.id (Raw X)) u

lemma render_natural (g : X → Y) (u : Grid n (Raw X)) :
    render n (plain (reindex g) n u) = reindex (send g) (render n u) := by
  rw [render,render,draw_plain,draw_send];rfl

lemma pad_origin (n : ℕ) : pad ∘ (origin n : X → Node X) = origin (n+1) := by
  funext x
  apply Prod.ext
  · change List.replicate n 0 ++ [0] = List.replicate (n+1) 0
    rw [← List.replicate_one,← List.replicate_add]
  · rfl

end FiniteOrderTools.Paths.Cube
