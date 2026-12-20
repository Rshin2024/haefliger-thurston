import PairedPalette

/-! Compatibility with normalized faces. No injectivity assumption
on rounding is needed. -/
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


lemma last_mem (v : List G) (g : v ≠ []) : last v ∈ v := by
  have t := List.dropLast_append_getLast g
  have l : last v = v.getLast g := by
    rw [last]
    conv_lhs => rw [←t,List.getLastD_concat]
  rw [l]
  exact List.getLast_mem _

lemma snoc_last (v : List G) (a : G) : last (v++[a]) = a := List.getLastD_concat

namespace Step
include step

lemma face_list (a : P.inside v) : Q.agree (normal v) (normal (v.map P.P.f)) := by
  by_cases t : v = []
  · subst v
    exact ⟨by simp [Palette.inside,normal,Refinement.Tuples.normalize],
      by simp [Palette.inside,normal,Refinement.Tuples.normalize],rfl⟩
  · rw [normal,normal,Refinement.Tuples.normalize,Refinement.Tuples.normalize,
      P.P.at_end,List.map_map]
    exact Q.indexed _ _ _ (fun _ h => step.face _ (a _ h) _ (a _ (last_mem v t)))

lemma raw_face (a : P.inside v) : Q.agree v (v.map P.P.f) := by
  have e (x : G) (u : x ∈ v) : Q.aligned x (P.P.f x) := by
    have b := step.face x (a x u) 1 P.unit
    simpa only [P.P.one,inv_one,mul_one] using b
  simpa only [List.map_id] using Q.indexed v id P.P.f e

lemma face_snoc (a : P.inside v) : Q.agree (v++[1]) ((v.map P.P.f)++[1]) := by
  have g : P.inside (v++[1]) := by
    intro x h
    rcases List.mem_append.mp h with h|h
    · exact a x h
    · rw [List.mem_singleton.mp h]
      exact P.unit
  simpa only [List.map_append,List.map_singleton,P.P.one] using step.raw_face g

end Step
end HaefligerThurston.Wall.Tuples.Paired
