import GridCounts

/-! Uniformly bounded charts for the entire prism, with absolute
multiplicities and on the normalized chain model. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
variable {B : Type} [Fintype B] [Nonempty B]
open scoped Classical
namespace Selectors
variable (s : Selectors Ω B)


lemma prism_width {l : List X} (e : l.length = n) :
    Built word (valid s.weights (n+1)) (cost B n) (prism s.weights X (word l)) := by
  induction n generalizing l with
  | zero =>
    have h : l=[] := List.length_eq_zero_iff.mp e
    rw [h,prism_empty]
    exact .zero
  | succ n ih =>
    cases l with
    | nil => simp at e
    | cons x l =>
      have f := faces_width (x::l)
      rw [e] at f
      have h : Built word (valid s.weights (n+1)) ((n+1)*cost B n)
          (prism s.weights X (faces (x::l))) := by
        apply f.substitute
        intro v hv
        exact ih (Nat.succ.inj (hv.length.trans e))
      rw [cost,prism_cons,sub_eq_add_neg]
      apply ((s.increment e).add h.neg).prepend_word
      intro v hv
      refine ⟨by rw [List.length_cons,hv.1],?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | h
      · exact fixed_tree _ _
      · exact hv.2 _ h

theorem controlled_prism {l : List X} (e : l.length = n+1) :
    Built word (valid s.weights (n+2)) (2^n * cost B (n+1))
      (prism s.weights X (raw X (simplex l))) :=
  (raw_width e).substitute _ (fun _ h => s.prism_width h)

end Selectors

open Wall
lemma counted {P : List X → Prop} {Y : Type} [AddCommGroup Y] {z : Raw X}
    (e : Built word P n z) (f : Raw X →+ Y) {R : Y → Prop}
    (h : ∀ l, P l → R (f (word l))) : Terms R n (f z) := by
  induction e with
  | zero => rw [map_zero];exact .zero
  | atom e => exact .single (h _ e)
  | neg _ ih => rw [map_neg];exact .neg ih
  | add _ _ a b => rw [map_add];exact .add a b
  | le _ e ih => exact .enlarge ih e

end HaefligerThurston.Diagram.Grid
