import SheetChange

/-! Telescope the partial replacements. An individual difference
lies in the kernel of the new zero-sheet restriction. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Smooth Fourier Fourier.Graph Fourier.Graph.Color
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))}
    {z : Cycle ι κ}
open Color.Source
variable {y : Bundle ι} {f h : Paint ι n}

def separate (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ → ℝ) :
    List ι → ι → Bundle ι →+ Bundle ι
  | [], _ => 0
  | i::l, j => separate E d A l j +
    (if j=i then change E d A l - change E d A (i::l) else 0)

lemma separate_cons (l : List ι) (i j : ι) (y : Bundle ι) :
    separate E d A (i::l) j y = separate E d A l j y +
      (if j=i then change E d A l y - change E d A (i::l) y else 0) := by
  rw [separate,AddMonoidHom.add_apply]
  split <;> rfl

lemma separate_sum (l : List ι) (y : Bundle ι) :
    ∑ i, separate E d A l i y = change E d A [] y - change E d A l y := by
  induction l with
  | nil => simp only [separate,AddMonoidHom.zero_apply,Finset.sum_const_zero,sub_self]
  | cons i l ih =>
    simp only [separate_cons,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true,ih,sub_add_sub_cancel]

lemma split_zero (l : List ι) (i : ι) (y : Bundle ι) :
    zeroSheet i (separate E d A l i y) = 0 := by
  induction l with
  | nil => rw [separate,AddMonoidHom.zero_apply,map_zero]
  | cons j l ih =>
    rw [separate_cons,map_add,ih,zero_add]
    split
    · rename_i e;subst j
      rw [map_sub,same_new,sub_self]
    · exact map_zero _

lemma sep_preserve {r : ℕ} (w : Terms (member E d A n) r (Source.unpack ι _ y))
    (e : y ∈ Diagram.Grid.genuine (base ι (Set ι))) (l : List ι) (i : ι)
    (f : Λ → Set ι) [Nonempty Λ] (v : restrictTo ι f y = 0) :
    restrictTo ι f (separate E d A l i y) = 0 := by
  have a (t : List ι) : restrictTo ι f (change E d A t y) = 0 :=
    preserve_kernel w _ _ f (Source.keep_zero e f v)
  induction l with
  | nil => rw [separate,AddMonoidHom.zero_apply,map_zero]
  | cons j l ih =>
    rw [separate_cons,map_add,ih,zero_add]
    split
    · rw [map_sub,a,a,sub_zero]
    · exact map_zero _

lemma sep_price (w : Terms (member E d A n) r (Source.unpack ι _ y))
    (l : List ι) (i : ι) :
    Terms (Single E d A n) (l.length * (r+r)) (separate E d A l i y) := by
  induction l with
  | nil => rw [separate,AddMonoidHom.zero_apply];exact Terms.empty
  | cons a l ih =>
    rw [separate_cons,List.length_cons,Nat.succ_mul]
    apply ih.add
    split
    · exact (cost w _ _).sub (cost w _ _)
    · exact Terms.empty

end HaefligerThurston.Sheets
