import TransportCore.PathsCubeMixed

/-!
# Bounded local incidence of the projection

At most five occurrences over one old occurrence can meet a given
new point. There is one static term and at most two unit edges
from each of the two interval sums. No factor depending on the
length of the axis is charged to local incidence.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Refinement Refinement.Tuples
open Finsupp (single)
open scoped Classical

variable {X : Type} {n M : ℕ} {p : X → ℕ} {l : List X}

def growth (M : ℕ) := 1+(M+M)
def price (n M : ℕ) : Budget (List ℕ) := allot ((growth M)^n) (5^n)

lemma axis_price (a : ∀ x ∈ l, p x ≤ M) (q : Piece n X) (e : Represents p l M q) :
    Pieces (Represents p l M) (extendCost (growth M) 5 q.1)
      (append false (axis p) n (piece q)) := by
  rcases q with ⟨c,_|⟨x,_|⟨y,xs⟩⟩⟩
  · exact False.elim (e.present rfl)
  · have h := e.inherited (List.mem_singleton_self x)
    rw [piece,append_one,axis_point,tile_vertex]
    exact (extension_one (e.stationary h (a x h))).raise
      (extend_le (Nat.le_add_right _ _) (by decide) _)
  · have h := e.inherited (List.mem_cons_self ..)
    have v := e.inherited (List.mem_cons_of_mem x (List.mem_cons_self ..))
    have b := a _ h
    have d := a _ v
    rw [piece,append_one,axis_step,map_add,map_sub,tile_vertex]
    have w := extension_one (e.stationary h b)
    have u := extension_segment d (fun i hi => e.moving (hi.trans_le d))
    have t := extension_segment b (fun i hi => e.moving (hi.trans_le b))
    have f := w.add (u.sub t)
    rw [extend_add,extend_add] at f
    exact f

lemma project_price (a : ∀ x ∈ l, p x ≤ M) (h : l ≠ []) (n : ℕ) :
    Pieces (Represents p l M) (price n M) (project p n (word l)) := by
  induction n with
  | zero =>
    rw [project_zero,price,pow_zero,pow_zero]
    refine Paid.single (t:=(Cell.unit,l)) ?_ (ticket_bounded _)
    exact ⟨⟨List.Subset.refl _,h,Nat.zero_add _⟩,trivial,fun v => False.elim (Nat.not_lt_zero _ v)⟩
  | succ n ih =>
    rw [project_next,price,pow_succ',pow_succ']
    exact ih.shift _ _ _ List.dropLast (axis_price a)

lemma sweep_price (a : ∀ x ∈ l, p x ≤ M) (q : Piece n X) (e : Represents p l M q) :
    Pieces (Located l (l.length+1)) (extendCost M 2 q.1)
      (append true (sweep p) n (piece q)) := by
  rcases q with ⟨c,_|⟨x,xs⟩⟩
  · exact False.elim (e.present rfl)
  have h := e.inherited (List.mem_cons_self ..)
  rw [piece,append_odd,sweep_step]
  exact (extension_segment (a x h) (fun i _ => e.toLocated.sweep i)).signed _

lemma homotopy_price (a : ∀ x ∈ l, p x ≤ M) (h : l ≠ []) (n : ℕ) :
    Pieces (Located l (l.length+1)) (allot (M*(growth M)^n) (2*5^n))
      (append true (sweep p) n (project p n (word l))) :=
  (project_price a h n).shift _ _ _ List.dropLast (sweep_price a)

def baseCell (c : Cell n) : Grid n ℤ := single c 1
def chargeCell (c : Cell n) := ticket c.uses

structure Shadow (p : X → ℕ) (l : List X) (M : ℕ) (c : Cell n) : Prop where
  size : c.dim+1=l.length
  bound : c.fits M
  retained : c.dim < n → ∀ g, c.uses g → ∃ x ∈ l, p x ∈ g

lemma collapse_price (a : ∀ x ∈ l, p x ≤ M) (h : l ≠ []) (n : ℕ) :
    Paid baseCell (Shadow p l M) chargeCell (price n M) (collapse p n (word l)) := by
  rw [collapse,AddMonoidHom.comp_apply]
  apply (project_price a h n).change
  rintro ⟨c,_|⟨x,_|⟨y,xs⟩⟩⟩ e
  · exact False.elim (e.present rfl)
  · rw [piece,plain_single,aug_point]
    exact Paid.one (t:=c) ⟨e.degree,e.bounded,e.retained⟩
  rw [piece,plain_single,aug_higher,Finsupp.single_zero];exact Paid.empty

end FiniteOrderTools.Paths.Cube
