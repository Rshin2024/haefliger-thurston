import DiagramCoinv

/-! Equivariance of the elementary operators used in lifting cycles. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement
variable {I J K : Type} {A R : Type} [Ring A] [Ring R]
    {D : DGA A} {C : DGA R} {L : Shape D} {M : Shape C}
    {φ : Map L M} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {X' : Matrix M h} {Y' : Matrix M l}
    {x : I →₀ A} {y : J →₀ A} {g : I → J →₀ A}

variable {G : Type} [Monoid G] {μ : G →* A} {ν : G →* R}


structure Balanced (s : Split φ) (μ : G →* A) (ν : G →* R) : Prop where
  unit : ∀ g, μ g ∈ L.grade 0
  pass : ∀ g, φ.f (μ g) = ν g
  lift : ∀ g a, s.lift (a * ν g) = s.lift a * μ g
  vertical : ∀ g a, s.H (a * μ g) = s.H a * μ g

def Matrix.complex (X : Matrix L h) : Differential (I →₀ A) :=
  ⟨X.d,X.square⟩

def Split.sweep (s : Split φ) (X : Matrix L h) : Retreat X.complex where
  h := s.vertical h
  J := ⊥
  stable _ u := by rw [AddSubgroup.mem_bot.mp u,map_zero];exact AddSubgroup.zero_mem _
  off _ u := by rw [AddSubgroup.mem_bot.mp u,map_zero]

namespace Balanced
variable {s : Split φ} (w : Balanced s μ ν)
include w

lemma projects : equivariant μ ν (φ.send (I:=I)) := by
  intro g z
  rw [φ.send_act,w.pass]

lemma sectionOp : equivariant ν μ (s.sectionOp (I:=I)) := by
  intro g z
  ext i
  rw [s.section_coeff,act_coeff,act_coeff,s.section_coeff,w.lift]

lemma verticalOp (h : I → ℕ) : equivariant μ μ (s.vertical h) := by
  intro g z
  ext i
  rw [s.vertical_coeff,act_coeff,act_coeff,s.vertical_coeff,w.vertical,sign_left]

lemma residual (X : Matrix L h) : equivariant μ μ (s.sweep X).q := by
  have e : equivariant μ μ (AddMonoidHom.id (I →₀ A)) := fun _ _ => rfl
  have d := d_constant w.unit X
  exact (e.sub (d.comp (w.verticalOp h))).sub ((w.verticalOp h).comp d)

lemma step (X : Matrix L h) (n : ℕ) : equivariant μ μ ((s.sweep X).step n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact (w.residual X).comp ih

lemma walk (X : Matrix L h) (n : ℕ) : equivariant μ μ ((s.sweep X).walk n) := by
  induction n with
  | zero => intro k x;rw [Retreat.walk_zero,Retreat.walk_zero,map_zero]
  | succ n ih => exact ih.add ((w.verticalOp h).comp (w.step X n))

end Balanced
end HaefligerThurston.Wall
