import TransportCore.PathsCubeBill
import TransportCore.AssemblyOrder

/-!
# Realizing a single mixed cell

Prisms use only corners of the input cube and original residual
labels. Their width depends only on the degree and number of axes.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Refinement Refinement.Tuples Assembly.Prism
open Finsupp (single)
open scoped Classical

variable {X Y : Type} {n m d w b : ℕ} {l : List X} {c : Cell n} {z : Raw X}

def Placed (c : Cell n) (l : List X) (u : List (Node X)) :=
  u.length = c.dim+l.length ∧ ∀ v ∈ u, c.uses v.1 ∧ v.2 ∈ l

def priceDraw (n d : ℕ) := (d+1)^n

lemma placed_point {u : List (Node X)} (e : Placed c l u) (i : ℕ) :
    Placed (.point i c) l (u.map (add i)) := by
  refine ⟨by rw [List.length_map,dim_point,e.1],?_⟩
  intro v h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  exact ⟨⟨_,rfl,(e.2 t ht).1⟩,(e.2 t ht).2⟩

lemma placed_edge {u v : List (Node X)} (e : Placed c l u) {i : ℕ}
    (h : Cross (add i) (add (i+1)) u v) : Placed (.edge i c) l v := by
  refine ⟨by rw [h.length,e.1,dim_edge];omega,?_⟩
  intro b hb
  obtain ⟨t,ht,rfl|rfl⟩ := h.source hb
  · exact ⟨⟨_,_,rfl,.inl rfl,(e.2 t ht).1⟩,(e.2 t ht).2⟩
  · exact ⟨⟨_,_,rfl,.inr rfl,(e.2 t ht).1⟩,(e.2 t ht).2⟩

lemma draw_price (c : Cell n) (l : List X) (a : c.dim+l.length ≤ d) :
    ListBound (Placed c l) (priceDraw n d) (render n (single c (word l))) := by
  unfold render priceDraw
  induction c with
  | unit =>
    rw [draw_base,AddMonoidHom.id_apply,reindex_word,pow_zero]
    apply ListBound.one
    refine ⟨by simp,?_⟩
    intro v m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact ⟨rfl,hx⟩
  | point i c ih =>
    rw [← H_one,draw_H,pow_succ]
    apply (ih a).map
    intro u hu
    rw [reindex_word]
    exact (ListBound.one (placed_point hu i)).weaker (by omega)
  | edge i c ih =>
    rw [← V_one,draw_V,pow_succ]
    rw [dim_edge] at a
    apply (ih (by omega)).map
    intro u hu
    refine ((ListBound.prism _ _ _).mono fun _ h => placed_edge hu h).weaker ?_
    rw [hu.1];omega

lemma raw_price {P Q : List X → Prop} (e : ListBound P m z) (U : X → Prop)
    (a : ∀ l, P l → Q l) (f : ∀ l, P l → ∀ x ∈ l, U x) :
    ListCost Q (m • ticket U) z := by
  induction e with
  | empty => rw [zero_smul];exact Paid.zero
  | @one xs h =>
    rw [one_smul]
    exact Paid.single (a xs h) (ticket_mono (f _ h))
  | neg _ ih => exact ih.neg
  | add _ _ ih ik => rw [add_smul];exact ih.add ik
  | weaker _ h ih =>
    apply ih.raise
    intro i;rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    exact Nat.mul_le_mul_right _ h

lemma draw_emit (a : c.dim+l.length ≤ d) {P : List (Node X) → Prop}
    (f : ∀ u, Placed c l u → P u) :
    ListCost P (rate (priceDraw n d) (priceDraw n d) (fun v : Node X => {v.1})
      (ticket c.uses)) (render n (single c (word l))) := by
  refine (raw_price (draw_price _ _ a) (fun v => c.uses v.1) f
    (fun _ h _ u => (h.2 _ u).1)).raise ?_
  intro v
  cases v with
  | none => rw [Pi.smul_apply,smul_eq_mul,ticket_width,rate_width,ticket_width]
  | some v => rw [Pi.smul_apply,smul_eq_mul,rate_one,ticket_fee,ticket_fee]

def Family (l : List X) (n d : ℕ) (u : List (Node X)) :=
  u.length=d ∧ ∀ v ∈ u, v.1.length=n ∧ v.2 ∈ l

lemma realize_cost {x : Grid n (Raw X)}
    (h : Pieces (Located l d) (allot w b) x) :
    ListCost (Family l n d) (allot (priceDraw n d*w) (priceDraw n d*b)) (render n x) := by
  apply h.shift _ _ _ Prod.fst
  rintro ⟨c,t⟩ u
  apply draw_emit u.degree.le
  intro v hv
  exact ⟨hv.1.trans u.degree,fun y hy =>
    ⟨(hv.2 y hy).1.length,u.inherited (hv.2 y hy).2⟩⟩

end FiniteOrderTools.Paths.Cube
