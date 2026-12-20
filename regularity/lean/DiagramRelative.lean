import DiagramLower

/-! Filling a cycle which vanishes after vertex projection modulo
constant right translations. The primitive itself projects to zero. -/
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

include p w

theorem swept (a : x ∈ low A h r) (t : φ.send x ∈ rel ν I) :
    (s.sweep X).step r x ∈ rel μ I := by
  have d : x - s.sectionOp (φ.send x) ∈ low A h r :=
    AddSubgroup.sub_mem _ a (s.section_low (φ.send_low a))
  have k : φ.send (x - s.sectionOp (φ.send x)) = 0 := by rw [map_sub,Split.section_send,sub_self]
  have v := Split.swept_zero p s k d
  rw [map_sub] at v
  rw [sub_eq_zero.mp v]
  exact (w.step X r).relates (w.sectionOp.relates t)

theorem relative (a : x ∈ low A h r) (c : X.d x ∈ rel μ I) (t : φ.send x ∈ rel ν I) :
    x - X.d ((s.sweep X).walk r x) ∈ rel μ I := by
  have e : X.d ((s.sweep X).walk r x) + (s.sweep X).walk r (X.d x) =
      x - (s.sweep X).step r x := (s.sweep X).telescope r x
  rw [eq_sub_of_add_eq e]
  have k := AddSubgroup.add_mem _ ((w.walk X r).relates c) (w.swept p a t)
  convert k using 1
  abel

end Balanced
end HaefligerThurston.Wall
