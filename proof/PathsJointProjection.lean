import PathsJointErase

/-!
# Inclusion-exclusion in the sheet kernels

This is a degreewise linear map on unnormalized palette lists. Its
image satisfies every requested test before labels are collected.
On an input in all the kernels it recovers the original coefficient.
-/

noncomputable section
namespace HaefligerThurston.Paths.Joint
open Fourier Fourier.Graph Fourier.Graph.Color Sheets
open Refinement Refinement.Tuples
open scoped Diagram Classical

variable {ι : Type} [Fintype ι] {n m : ℕ} {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
  {y : Bundle ι} {L : List ι} {o : Option ι} {u v : Set ι → Prop}

def sieve (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ → ℝ) :
    List (Option ι) → (Set ι → Prop) → RawPaint ι →+ Bundle ι
  | [],u => overwrite E d A u ∅
  | o::l,u => sieve E d A l u - sieve E d A l (fun s => u s ∨ mask o s)

lemma sieve_next (x : RawPaint ι) (l : List (Option ι)) (o : Option ι) (u : Set ι → Prop) :
    sieve E d A (o::l) u x = sieve E d A l u x - sieve E d A l (fun s => u s ∨ mask o s) x := by
  rw [sieve,AddMonoidHom.sub_apply]

lemma test_eq (x : RawPaint ι) (l : List (Option ι)) (b : ∀ s, ¬mask o s → (u s ↔ v s)) :
    test o (sieve E d A l u x) = test o (sieve E d A l v x) := by
  induction l generalizing u v with
  | nil => exact restrict_same (Subtype.val : Kept o → Set ι) (fun s => b s.val s.property)
  | cons t l ih =>
    rw [sieve_next,sieve_next,map_sub,map_sub,ih b,ih (u:=fun s => u s ∨ mask t s)
      (v:=fun s => v s ∨ mask t s) (fun s e => or_congr (b s e) Iff.rfl)]

lemma sieve_pass (x : RawPaint ι) {l : List (Option ι)} (e : o ∈ l) (u : Set ι → Prop) :
    test o (sieve E d A l u x) = 0 := by
  induction l generalizing u with
  | nil => simp at e
  | cons t l ih =>
    rw [sieve_next,map_sub]
    rcases List.mem_cons.mp e with rfl|a
    · apply sub_eq_zero.mpr
      apply test_eq
      intro s b;simp [b]
    rw [ih a,ih a,sub_self]

lemma sieve_price {x : RawPaint ι} (g : Terms (Source.member E d A n) m x)
    (l : List (Option ι)) (u : Set ι → Prop) :
    Terms (Color.Single E d A n) (2^l.length*m) (sieve E d A l u x) := by
  induction l generalizing u with
  | nil => rw [List.length_nil,pow_zero,one_mul,sieve];exact Sheets.cost g _ _
  | cons o l ih =>
    rw [sieve_next,List.length_cons,pow_succ',mul_assoc,two_mul]
    exact (ih _).sub (ih _)

variable [Nonempty ι]

lemma sieve_zero (g : Terms (Source.member E d A n) m (Source.unpack ι _ y))
    (e : y ∈ Diagram.Grid.genuine (base ι (Set ι))) (l : List (Option ι))
    (b : ∀ s, mask o s → u s) (h : test o y=0) :
    sieve E d A l u (Source.unpack ι _ y) = 0 := by
  induction l generalizing u with
  | nil => exact overwrite_zero g e b h
  | cons t l ih =>
    rw [sieve_next,ih b,ih (u:=fun s => u s ∨ mask t s) (fun s m => .inl (b s m)),sub_zero]

lemma sieve_recovers (g : Terms (Source.member E d A n) m (Source.unpack ι _ y))
    (e : y ∈ Diagram.Grid.genuine (base ι (Set ι))) (l : List (Option ι))
    (h : ∀ o ∈ l, test o y=0) :
    sieve E d A l (fun _ => False) (Source.unpack ι _ y) = y := by
  induction l with
  | nil =>
    have t : (fun _ : Set ι => False) = hit [] := by funext x;simp [hit]
    rw [sieve,t];exact change_empty e
  | cons o l ih =>
    rw [sieve_next,ih (fun i b => h _ (List.mem_cons_of_mem _ b)),
      sieve_zero g e _ (u:=fun s => False ∨ mask o s) (fun _ b => .inr b) (h o List.mem_cons_self),
      sub_zero]

def projector (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ → ℝ) (L : List ι) :=
  sieve E d A (names L) (fun _ => False)

omit [Nonempty ι] in
lemma projector_valid (x : RawPaint ι) : memberOf L (projector E d A L x) :=
  all_tests.mpr fun _ h => sieve_pass _ h _

lemma projector_fixes (g : Terms (Source.member E d A n) m (Source.unpack ι _ y))
    (e : y ∈ Diagram.Grid.genuine (base ι (Set ι))) (h : memberOf L y) :
    projector E d A L (Source.unpack ι _ y) = y :=
  sieve_recovers g e _ (all_tests.mp h)

end HaefligerThurston.Paths.Joint
