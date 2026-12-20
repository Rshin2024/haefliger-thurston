import TransportCore.WallTuples
import TransportCore.WallModule

/-! Nonnegative chain degrees in a parity algebra. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}


open FiniteOrderTools.Refinement

structure Shape (D : DGA A) where
  grade : ℕ → AddSubgroup A
  unit : 1 ∈ grade 0
  bottom : ∀ {x}, x ∈ grade 0 → D.d x = 0
  down : ∀ {n x}, x ∈ grade (n+1) → D.d x ∈ grade n
  mul : ∀ {n m x y}, x ∈ grade n → y ∈ grade m → x*y ∈ grade (n+m)
  parity : ∀ {n x}, x ∈ grade n → D.s x = sign A n x
  positive : ∀ {n x}, x ∈ grade (n+1) → D.e x = 0

variable {D : DGA A} (L : Shape D)

lemma Shape.down' {n : ℕ} {x : A} (h : x ∈ L.grade n) :
    D.d x ∈ L.grade (n-1) := by
  cases n with
  | zero => rw [L.bottom h]; exact AddSubgroup.zero_mem _
  | succ n => exact L.down h

structure Map {R : Type} [Ring R] {C : DGA R} (L : Shape D) (M : Shape C) where
  f : A →+* R
  chain : ∀ a, C.d (f a) = f (D.d a)
  deg : ∀ {n a}, a ∈ L.grade n → f a ∈ M.grade n
  eps : ∀ a, C.e (f a) = D.e a

structure Split {R : Type} [Ring R] {C : DGA R} {L : Shape D} {M : Shape C} (φ : Map L M) where
  lift : R →+ A
  section_eq : ∀ r, φ.f (lift r) = r
  deg : ∀ {n r}, r ∈ M.grade n → lift r ∈ L.grade n
  H : A →+ A
  rise : ∀ {n a}, a ∈ L.grade n → H a ∈ L.grade (n+1)
  projected : ∀ a, φ.f (H a) = 0
  filler : ∀ a, φ.f a = 0 → D.d (H a) + H (D.d a) = a

namespace Tuples
open FiniteOrderTools.Refinement.Tuples
variable {G U : Type} [Monoid G] [Monoid U]

def shape (G : Type) [Monoid G] : Shape (ringData G) where
  grade := level G
  unit := gen_degree 1 []
  bottom := d_bottom
  down := d_level
  mul := mix_grade (·*·)
  parity := twist_grade
  positive := supported_eps

def push (p : G →* U) : Map (shape G) (shape U) where
  f := {
    toAddMonoidHom := induced p
    map_one' := by
      change induced p (simplex [1]) = simplex [1]
      rw [induced_simplex,List.map_singleton,map_one]
    map_mul' := push_product p (map_mul p) }
  chain := induced_chain p
  deg := induced_level p
  eps := eps_map p

end Tuples
end FiniteOrderTools.Wall
