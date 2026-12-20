import PairedVisible

/-! First and last vertices in a finite table. Only the powers in
the original pair accuracy pay for the size of this table. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge

open Coords
open scoped Classical
variable {i : I} {v u : List G} {a b : G}

open Bridge.Scale
variable {R : Scale G} {S : Tags I} {V : Tags J} {τ : I → Bool}
    {t s : Pin I G}

variable {P Q : Palette I G} {α : Mark Y} {A : Contraction α} {F : Link I J G}
    {W : Total I J G}


structure Permitted (P : Palette I G) (R : Scale G) (S : Tags I) : Prop where
  labels : ∀ i ∈ P.tag, S.ok 0 i
  start : ∀ g ∈ P.points, R.near 0 false g 1
  close : ∀ g ∈ P.points, R.near 0 true g (P.P.f g)

namespace Permitted
variable (p' : Permitted P R S)
include p'

lemma begins (v : List G) (a : P.inside v) :
    R.near 0 true (last v) (P.P.f (last v)) := by
  by_cases t : v = []
  · subst v;exact p'.close _ P.unit
  · exact p'.close _ (a _ (last_mem _ t))

lemma old_term (t : i ∈ P.tag) (s : P.inside v)
    (d : h i+v.length=n+1) (c : v ≠ []) :
    R.slot S h (fun _ => false) 1 false n (atList i v) := by
  have g : R.Good 1 false false P.points :=
    ⟨fun a ha b hb => Scale.trans (p'.start a ha) (R.symm (p'.start b hb)),by simp⟩
  have e := List.length_pos_iff.mpr c
  exact ⟨i,simplex v,v.length-1,S.mono (Nat.zero_le _) (p'.labels _ t),
    ⟨_,g,v,by omega,s,rfl⟩,by omega,rfl⟩

lemma old_list (t : i ∈ P.tag) (s : P.inside v) (d : h i+v.length=n+1) :
    R.Before S h 1 n (atList i v) := by
  by_cases q : v=[]
  · subst v;rw [at_empty];exact Terms.empty
  exact single_batch (p'.old_term t s d q)

end Permitted

lemma alone (e : R.near k true a b) : R.word k true false 1 (edge a b) := by
  have t : R.Good k true false ({a,b}:Set G) := by
    refine ⟨?_,by simp⟩
    intro u h v g
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h g
    rcases h with rfl|rfl <;> rcases g with rfl|rfl
    · exact R.self e
    · exact e
    · exact R.symm e
    · exact R.self (R.symm e)
  exact ⟨_,t,[a,b],rfl,by simp,rfl⟩

end HaefligerThurston.Wall.Tuples.Paired
