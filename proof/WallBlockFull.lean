import WallBlockValid
import Mathlib.Data.Fintype.EquivFin

/-! Balanced assembly of a resolution for any finite nonempty
family of monoids. The construction and all operations are fixed
before choosing the admissible sets for the coordinates. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {ι : Type} {Z : ι → Type} [∀ i, Monoid (Z i)] {k r p q n : ℕ}

namespace Block
open Test


def Complete (b : Block Z) :=
  ∀ C : Probes Z, (∀ i U, (C i).good 0 U) → ∀ j, (b.test C).label 0 j

lemma complete_single (Z : ι → Type) [∀ i, Monoid (Z i)] [Subsingleton ι] (i : ι) :
    (single Z i).Complete := by
  intro C e j u _
  exact ⟨Set.univ,e _ _,fun _ _ => trivial⟩

lemma complete_joint {P : ι → Prop} [DecidablePred P]
    {X : Block (part Z P)} {Y : Block (part Z (other P))}
    (a : X.Complete) (b : Y.Complete) : (combine X Y).Complete := by
  intro C h j
  exact ⟨a (fun i => C i.val) (fun _ _ => h _ _) j.1,
    b (fun i => C i.val) (fun _ _ => h _ _) j.2⟩

theorem build_full (Z : ι → Type) [∀ i, Monoid (Z i)] [Fintype ι]
    (m : 0 < Fintype.card ι) (e : Fintype.card ι ≤ 2^n) :
    ∃ b : Block Z, b.Valid n ∧ b.Complete := by
  classical
  induction n generalizing ι with
  | zero =>
    rw [pow_zero] at e
    let _ := Fintype.card_le_one_iff_subsingleton.mp e
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp m
    exact ⟨_,valid_single Z i 0,complete_single Z i⟩
  | succ n ih =>
    by_cases t : Fintype.card ι ≤ 1
    · let _ := Fintype.card_le_one_iff_subsingleton.mp t
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp m
      exact ⟨_,valid_single Z i (n+1),complete_single Z i⟩
    rw [pow_succ] at e
    let k := min (Fintype.card ι-1) (2^n)
    have p : 0 < 2^n := Nat.pow_pos (by decide)
    obtain ⟨s,_,a⟩ := Finset.exists_subset_card_eq
      (s:=(Finset.univ : Finset ι)) (n:=k) (by rw [Finset.card_univ];unfold k;omega)
    let S : ι → Prop := fun x => x ∈ s
    have first : Fintype.card (Subtype S) = k := (Fintype.card_coe s).trans a
    have second : Fintype.card (Subtype (other S)) = Fintype.card ι-k :=
      (Fintype.card_subtype_compl S).trans (congrArg (Fintype.card ι - ·) first)
    have l : k = min (Fintype.card ι-1) (2^n) := rfl
    obtain ⟨X,x⟩ := ih (part Z S) (by omega) (by omega)
    obtain ⟨Y,y⟩ := ih (part Z (other S)) (by omega) (by omega)
    exact ⟨combine X Y,valid_joint x.1 y.1,complete_joint x.2 y.2⟩

theorem full_balanced (Z : ι → Type) [∀ i, Monoid (Z i)] [Fintype ι] [Nonempty ι] :
    ∃ b : Block Z, b.Valid (Nat.clog 2 (Fintype.card ι)) ∧ b.Complete :=
  build_full Z Fintype.card_pos (Nat.le_pow_clog (by decide) _)

end Block
end HaefligerThurston.Wall.Tuples
