import TransportCore.WallBarRate
import TransportCore.WallRetractionDG

/-! Biadditive expressions in two columns. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp FiniteOrderTools.Refinement
variable {A R V : Type} [AddCommGroup A] [AddCommGroup R] [AddCommGroup V] 
    {I J : Type} {n m k : ℕ}

def curryLift (f : J → A →+ R →+ V) : A →+ (J →₀ R) →+ V where
  toFun a := liftAddHom (fun j => f j a)
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    induction y using Finsupp.induction with
    | zero => simp
    | single_add j a _ _ _ ih =>
      rw [map_add,liftAddHom_apply_single,ih,map_zero,AddMonoidHom.zero_apply]
      simp
  map_add' a b := by
    apply AddMonoidHom.ext
    intro y
    induction y using Finsupp.induction with
    | zero => simp
    | single_add j r _ _ _ ih =>
      rw [map_add,liftAddHom_apply_single,ih,map_add,AddMonoidHom.add_apply]
      simp only [AddMonoidHom.add_apply,map_add,liftAddHom_apply_single]

def grid (f : I → J → A →+ R →+ V) : (I →₀ A) →+ (J →₀ R) →+ V :=
  liftAddHom (fun i => curryLift (f i))

lemma grid_single (f : I → J → A →+ R →+ V) (i : I) (j : J) (a : A) (b : R) :
    grid f (single i a) (single j b) = f i j a b := by
  rw [grid,liftAddHom_apply_single]
  exact liftAddHom_apply_single _ _ _

def combine {T : Type} [AddCommGroup T] (f : A →+ R →+ V) (p : V →+ T) : A →+ R →+ T where
  toFun a := p.comp (f a)
  map_zero' := by ext;simp
  map_add' a b := by ext; simp

lemma signed_first (f : A →+ R →+ V) (n : ℕ) (a : A) (r : R) :
    f (sign A n a) r = sign V n (f a r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sign_succ,map_neg,AddMonoidHom.neg_apply,ih,sign_succ]

lemma sign_commute (a : A) (n m : ℕ) :
    sign A n (sign A m a) = sign A m (sign A n a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sign_succ,sign_succ,ih,map_neg]

end FiniteOrderTools.Wall
