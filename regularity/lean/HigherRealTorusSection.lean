import WallTerms
import RefinementNormalize

/-!
# A normalized section that preserves vertex restrictions

Send a nonempty homogeneous tuple to
 (x₀−x₁) ⊗ (x₁−x₂) ⊗ ... ⊗ (xₙ₋₁−xₙ) ⊗ xₙ.
This is natural for every vertex map. It kills repetitions, commutes
with deletion, and yields at most twice as many terms per edge.
In particular it applies to a pair by expanding the list of pairs
before either projection, even when one projection is degenerate.
-/

noncomputable section
namespace HaefligerThurston.Prelim
open Refinement Refinement.Tuples

variable {X Y : Type}

def alternate : List X → Raw X
  | [] => word []
  | [x] => word [x]
  | x::y::xs => prepend x (alternate (y::xs)) - prepend y (alternate (y::xs))

def liftAlt (X : Type) : Raw X →+ Raw X := FreeAbelianGroup.lift alternate

lemma liftAlt_word (v : List X) : liftAlt X (word v) = alternate v :=
  FreeAbelianGroup.lift_apply_of _ _

lemma alt_removed {v : List X} (h : Degenerate v) : alternate v = 0 := by
  induction h with
  | repeated x xs => rw [alternate,sub_self]
  | @extend x xs h ih =>
    cases xs with
    | nil => cases h
    | cons y xs => rw [alternate,ih,map_zero,map_zero,sub_zero]

lemma alt_diff (x y : X) (z : Raw X) :
    liftAlt X (prepend x z) - liftAlt X (prepend y z) =
      prepend x (liftAlt X z) - prepend y (liftAlt X z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of v =>
    change liftAlt X (prepend x (word v)) - liftAlt X (prepend y (word v)) = _
    rw [prepend_word,prepend_word,liftAlt_word,liftAlt_word]
    cases v with
    | nil => rw [alternate,alternate];rfl
    | cons a v =>
      change alternate (x::a::v) - alternate (y::a::v) =
        prepend x (liftAlt X (word (a::v))) - prepend y (liftAlt X (word (a::v)))
      rw [alternate, alternate, liftAlt_word]; abel
  | neg _ i => simp only [map_neg]; rw [eq_add_of_sub_eq i]; abel
  | add _ _ i j =>
    simp only [map_add]
    rw [add_sub_add_comm,i,j,add_sub_add_comm]

lemma alt_repeat (x : X) (z : Raw X) : liftAlt X (prepend x (prepend x z)) = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of v =>
    change liftAlt X (prepend x (prepend x (word v))) = _
    rw [prepend_word,prepend_word,liftAlt_word,alt_removed (.repeated _ _)]
  | neg _ i => simp only [map_neg,i,neg_zero]
  | add _ _ i j => simp only [map_add,i,j,add_zero]

lemma alt_faces (v : List X) : boundary X (alternate v) = liftAlt X (faces v) := by
  induction v with
  | nil => rw [alternate,boundary_word,faces_nil,map_zero]
  | cons x v ih =>
    cases v with
    | nil =>
      rw [alternate,boundary_word,faces_cons,faces_nil,map_zero,sub_zero,liftAlt_word,alternate]
    | cons y v =>
      have he : liftAlt X (prepend y (faces (y::v))) = alternate (y::v) := by
        rw [faces_cons,map_sub,prepend_word,map_sub,liftAlt_word,alt_repeat,sub_zero]
      have hw := alt_diff x y (faces (y::v))
      rw [he] at hw
      rw [alternate,map_sub,boundary_prepend,boundary_prepend,ih,
        faces_cons x (y::v),map_sub,liftAlt_word,eq_add_of_sub_eq hw]
      abel

lemma alt_chain (z : Raw X) : boundary X (liftAlt X z) = liftAlt X (boundary X z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of v =>
    change boundary X (liftAlt X (word v)) = liftAlt X (boundary X (word v))
    rw [liftAlt_word,boundary_word,alt_faces]
  | neg _ i => simp only [map_neg,i]
  | add _ _ i j => simp only [map_add,i,j]

lemma alt_natural (f : X → Y) (v : List X) :
    reindex f (alternate v) = alternate (v.map f) := by
  induction v with
  | nil => rw [alternate,List.map_nil,alternate,reindex_word,List.map_nil]
  | cons x v ih =>
    cases v with
    | nil => rw [List.map_singleton,alternate,alternate,reindex_word,List.map_singleton]
    | cons y v => rw [List.map_cons,List.map_cons,alternate,alternate,map_sub,
        reindex_prepend,reindex_prepend,ih,List.map_cons]

lemma alt_degenerate (v : List X) : alternate v - word v ∈ degenerateChains X := by
  induction v with
  | nil => rw [alternate,sub_self];exact AddSubgroup.zero_mem _
  | cons x v ih =>
    cases v with
    | nil => rw [alternate,sub_self];exact AddSubgroup.zero_mem _
    | cons y v =>
      have hu := prepend_degenerate x ih
      have hw := prepend_degenerate y ih
      rw [map_sub,prepend_word] at hu hw
      have ht := (degenerateChains X).add_mem hw (degenerate_word (.repeated y v))
      rw [sub_add_cancel] at ht
      rw [alternate,sub_right_comm]
      exact (degenerateChains X).sub_mem hu ht

lemma alt_section (v : List X) : q X (alternate v) = simplex v := by
  rw [simplex,← sub_eq_zero,← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (removed_degenerate (alt_degenerate v))

def Packet (S : Set X) (n : ℕ) (z : Raw X) :=
  ∃ xs : List X, xs.length = n ∧ (∀ x ∈ xs, x ∈ S) ∧ z = word xs

lemma packet_prepend {S : Set X} {n k : ℕ} {z : Raw X} {x : X}
    (h : Terms (Packet S n) k z) (hx : x ∈ S) :
    Terms (Packet S (n+1)) k (prepend x z) := by
  apply h.change
  rintro _ ⟨v,rfl,hv,rfl⟩
  exact ⟨x::v,rfl,List.forall_mem_cons.mpr ⟨hx,hv⟩,prepend_word _ _⟩

lemma alt_packet {S : Set X} {v : List X} (h : ∀ x ∈ v, x ∈ S) :
    Terms (Packet S v.length) (2^v.length) (alternate v) := by
  induction v with
  | nil => exact (Terms.single ⟨[],rfl,h,rfl⟩).enlarge (by simp)
  | cons x v ih =>
    cases v with
    | nil => exact (Terms.single ⟨[x],rfl,h,rfl⟩).enlarge (by simp)
    | cons y v =>
      have hk := ih (List.forall_mem_cons.mp h).2
      rw [alternate,List.length_cons,pow_succ,mul_two]
      exact (packet_prepend hk (h x (by simp))).sub (packet_prepend hk (h y (by simp)))

end HaefligerThurston.Prelim
