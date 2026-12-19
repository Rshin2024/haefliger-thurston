import BridgeSolveCone
import BridgeScoped

/-! Monotone tests for coarse and fine diameter, including a budget
for walking through a local component. Both endpoints of a permitted
pair are admissible actors at that level. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {m n k p r q v : ℕ} {i : I} {j : J}
    {a b c u : G} {d f : Bool}


structure Scale (G : Type) [Group G] where
  price : Price
  near : ℕ → Bool → G → G → Prop
  unit : ∀ k, near k true 1 1
  symm : ∀ {k f a b}, near k f a b → near k f b a
  self : ∀ {k f a b}, near k f a b → near k true a a
  weak : ∀ {k f a b}, near k f a b → near k false a b
  mono : ∀ {k j f a b}, k ≤ j → near k f a b → near j f a b
  inv : ∀ {k f a b}, near k f a b → near (k+1) f a⁻¹ b⁻¹
  mul : ∀ {k f a b c u}, near k f a b → near k f c u → near (k+1) f (a*c) (b*u)
  path : ∀ {k n a b}, n ≤ 2 * price.w k + 2 → near k true a a →
    Walk (near k false) a b n → near (k+1) false a b

namespace Scale
variable {R : Scale G}

lemma tag (t : R.near k true a b) (f : Bool) : R.near k f a b := by
  cases f with
  | false => exact R.weak t
  | true => exact t

lemma soften (p : f = true → d = true) (t : R.near k d a b) : R.near k f a b := by
  cases f with
  | false => exact R.weak t
  | true => rwa [p rfl] at t

lemma up (t : R.near k d a b) : R.near (k+1) d a b := R.mono (Nat.le_succ _) t

lemma trans (t : R.near k d a b) (s : R.near k d b c) : R.near (k+1) false a c :=
  R.path (n:=2) (by omega) (R.self t)
    (.next (.inl (R.weak t)) (.next (.inl (R.weak s)) (.nil _)))

lemma right (t : R.near k d a b) (e : R.near k true c c) :
    R.near (k+1) d (a*c) (b*c) := R.mul t (tag e _)

lemma left (t : R.near k d a b) (e : R.near k true c c) :
    R.near (k+1) d (c*a) (c*b) := R.mul (tag e _) t

lemma ratio (t : R.near k d a b) : R.near (k+2) d (a*b⁻¹) 1 := by
  have q := right (up t) (R.inv (R.self (R.symm t)))
  rwa [mul_inv_cancel] at q

end Scale
end HaefligerThurston.Wall.Tuples.Bridge
