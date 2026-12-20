import DiagramLink

/-! Exact transition identity on the quotient by constant
translations. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement
variable {I J K : Type} {A R : Type} [Ring A] [Ring R]
    {D : DGA A} {C : DGA R} {L : Shape D} {M : Shape C}
    {φ : Map L M} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {X' : Matrix M h} {Y' : Matrix M l}
    {x : I →₀ A} {y : J →₀ A} {g : I → J →₀ A}

variable {G : Type} [Monoid G] {μ : G →* A} {ν : G →* R}

namespace Balanced
variable {s : Split φ} (w : Balanced s μ ν) (p : X.Port X' φ)

variable (q : Y.Port Y' φ) {F : Arrow X Y} {F' : Arrow X' Y'}
    {u : I →₀ R} {v b : J →₀ R}
include p q w

lemma gap_closed (a : u ∈ graded M h n) (c : v ∈ graded M l n)
    (e : X'.d u ∈ rel ν I) (f : Y'.d v ∈ rel ν J) :
    Y.d (s.gap F n u v b) ∈ rel μ J := by
  rw [Split.gap,map_sub,map_sub,Y.square,sub_zero,F.passes]
  exact AddSubgroup.sub_mem _ (w.cycle q c f)
    ((arrow_constant μ F).relates (w.cycle p a e))

omit w p in
lemma gap_sent (t : F.Projects φ F')
    (r : v - F'.apply u - Y'.d b ∈ rel ν J) (n : ℕ) (s : Split φ) :
    φ.send (s.gap F n u v b) ∈ rel ν J := by
  rw [Split.gap,map_sub,map_sub,F.sends t,Y.passes _ _ q,s.cycle_evaluates,
    s.cycle_evaluates,s.section_send]
  exact r

theorem link (a : u ∈ graded M h n) (c : v ∈ graded M l n) (z : b ∈ graded M l (n+1))
    (e : X'.d u ∈ rel ν I) (f : Y'.d v ∈ rel ν J) (t : F.Projects φ F')
    (r : v - F'.apply u - Y'.d b ∈ rel ν J) :
    s.liftCycle Y n v - F.apply (s.liftCycle X n u) - Y.d (s.liftLink F n u v b) ∈ rel μ J := by
  rw [Split.liftLink,map_add,←sub_sub]
  exact w.relative q (depth (s.gap_grade F a c z)) (w.gap_closed p q a c e f)
    (gap_sent q t r n s)

end Balanced
end HaefligerThurston.Wall
