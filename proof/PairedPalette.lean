import PairedLast

/-! Vertex representatives at two adjacent degrees. A single rule
applies to all allowable old labels at a given degree. -/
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

variable {α : Mark Y} {A : Contraction α} {F : Link I J G} {w : Total I J G}


structure Palette (I G : Type) [Group G] where
  tag : Set I
  points : Set G
  P : Rounding G
  unit : 1 ∈ points
  remains : ∀ g ∈ points, P.f g ∈ points

namespace Palette
variable (U : Palette I G)
def inside (v : List G) := ∀ g ∈ v, g ∈ U.points

def aligned (a b : G) :=
  a ∈ U.points ∧ b ∈ U.points ∧ U.P.f a = U.P.f b

def agree (v w : List G) :=
  U.inside v ∧ U.inside w ∧ v.map U.P.f = w.map U.P.f

lemma mapped (e : U.inside v) : U.agree v (v.map U.P.f) := by
  refine ⟨e,?_,(U.P.twice _).symm⟩
  intro g h
  obtain ⟨b,s,rfl⟩ := List.mem_map.mp h
  exact U.remains _ (e _ s)

lemma length_eq (e : U.agree v u) : v.length = u.length := by
  simpa using congrArg List.length e.2.2

lemma indexed {Z : Type} (w : List Z) (g f : Z → G)
    (a : ∀ z ∈ w, U.aligned (g z) (f z)) : U.agree (w.map g) (w.map f) := by
  refine ⟨?_,?_,?_⟩
  · intro _ h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact (a _ hz).1
  · intro _ h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact (a _ hz).2.1
  · rw [List.map_map,List.map_map]
    exact List.map_congr_left fun _ h => (a _ h).2.2

end Palette

structure Step (X : Matrix (shape G) h) (P Q : Palette I G) : Prop where
  old : P.tag ⊆ Q.tag
  face : ∀ x ∈ P.points, ∀ y ∈ P.points, Q.aligned (x*y⁻¹) (P.P.f x*(P.P.f y)⁻¹)
  row : ∀ i ∈ P.tag, ∀ t ∈ (pack (X.row i)).support,
    t.1 ∈ Q.tag ∧ ∀ a ∈ t.2.val, ∀ b ∈ t.2.val, ∀ x ∈ P.points,
      Q.aligned (a*x*b⁻¹) (a*P.P.f x*b⁻¹)

def Matched (h : I → ℕ) (l : J → ℕ) (F : Link I J G) (n : ℕ) (Q : Palette I G) :=
  ∀ i ∈ Q.tag, ∀ v w, h i + v.length = n → last v = 1 → last w = 1 → Q.agree v w →
    F (atList i v) - F (atList i w) ∈ low (Normal G) (totalHeight h l) n

lemma matched_zero (h : I → ℕ) (l : J → ℕ) (Q : Palette I G) :
    Matched h l 0 0 Q := by intro i t v w e a b g;simp

end HaefligerThurston.Wall.Tuples.Paired
