import PairedPositive

/-! One step of the pairing induction. The homotopy is defined
everywhere, the agreement statement holds within the given palette. -/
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

variable {P Q : Palette I G} (step : Step X P Q)

variable (g : Ready X A F n) (M : Matched h l F n Q)
    (t : i ∈ P.tag) (s : P.inside v) (b' : last v=1) (c : h i + v.length=n+1)


include step M g

lemma residual_low (t : i ∈ P.tag) (s : P.inside v) (b : last v = 1)
    (c : h i + v.length=n+1) :
    residual X A F P.P.f i v ∈ low (Normal G) (totalHeight h l) n := by
  rcases at_fin b with q|q
  · rw [q]
    have w := congrArg List.length q
    rw [List.length_append,List.length_singleton] at w
    exact residual_snoc step g M t (by omega) (fun _ e => s _ (List.mem_of_mem_dropLast e))
  · subst v
    simp [residual,corner,normal,Refinement.Tuples.normalize,at_empty]

theorem advance_match : Matched h l (next X A n F P.P.f) (n+1) P := by
  intro i t v u e a b q
  have d : h i + u.length=n+1 := by rw [←P.length_eq q,e]
  have c := g.same P.P a e (residual_low step g M t q.1 a e)
  have f := g.same P.P b d (residual_low step g M t q.2.1 b d)
  rw [q.2.2] at c
  simpa only [sub_sub_sub_cancel_right] using AddSubgroup.sub_mem _ c f

end HaefligerThurston.Wall.Tuples.Paired
