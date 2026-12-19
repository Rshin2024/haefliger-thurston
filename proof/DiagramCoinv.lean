import DiagramLiftArrow
import WallRetreat

/-! Quotienting by constant right elements in a free chain module. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement
variable {I J K : Type} {A R : Type} [Ring A] [Ring R]
    {D : DGA A} {C : DGA R} {L : Shape D} {M : Shape C}
    {φ : Map L M} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {X' : Matrix M h} {Y' : Matrix M l}
    {x : I →₀ A} {y : J →₀ A} {g : I → J →₀ A}

variable {G : Type} [Monoid G] {μ : G →* A} {ν : G →* R}


def constant (μ : G →* A) (I : Type) : Translations G (I →₀ A) where
  op g := act (μ g)
  one x := by rw [map_one,act_one]
  mul g t x := by rw [acted,map_mul]

abbrev rel (μ : G →* A) (I : Type) := (constant μ I).relations

def equivariant (μ : G →* A) (ν : G →* R)
    (f : (I →₀ A) →+ (J →₀ R)) := ∀ g z, f (act (μ g) z) = act (ν g) (f z)

lemma equivariant.relates {f : (I →₀ A) →+ (J →₀ R)}
    (e : equivariant μ ν f) (a : x ∈ rel μ I) : f x ∈ rel ν J :=
  RightLinear.descends (α:=constant μ I) (β:=constant ν J) e a

lemma equivariant.sub {f g : (I →₀ A) →+ (J →₀ R)}
    (e : equivariant μ ν f) (a : equivariant μ ν g) :
    equivariant μ ν (f-g) := by
  intro k x
  rw [AddMonoidHom.sub_apply,e,a,AddMonoidHom.sub_apply,map_sub]

lemma equivariant.add {f g : (I →₀ A) →+ (J →₀ R)}
    (e : equivariant μ ν f) (a : equivariant μ ν g) :
    equivariant μ ν (f+g) := by
  intro k x
  rw [AddMonoidHom.add_apply,e,a,AddMonoidHom.add_apply,map_add]

lemma equivariant.comp {B : Type} [Ring B] {σ : G →* B}
    {f : (I →₀ A) →+ (J →₀ R)} {g : (J →₀ R) →+ (K →₀ B)}
    (e : equivariant ν σ g) (a : equivariant μ ν f) :
    equivariant μ σ (g.comp f) := by
  intro k x
  rw [AddMonoidHom.comp_apply,a,e,AddMonoidHom.comp_apply]

lemma d_constant (v : ∀ g, μ g ∈ L.grade 0) (X : Matrix L h) :
    equivariant μ μ X.d := by
  intro g x
  apply column_eq (X.d.comp (act (μ g))) ((act (μ g)).comp X.d)
  intro i _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,act_single,Matrix.d,total_single,total_single,
    map_add,act_single,acted,D.Leibniz,L.bottom (v g),mul_zero,add_zero,sign_left]

lemma arrow_constant (μ : G →* A) (F : Arrow X Y) :
    equivariant μ μ F.apply := fun _ _ => F.right _ _

end HaefligerThurston.Wall
