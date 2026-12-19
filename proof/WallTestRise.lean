import WallTestDiff

/-! On a product of two clusters the vertical correction has a
uniform degree bound independent of the number of leaves below. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {F G I J : Type} [Monoid F] [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {n m p q d r k u v : ℕ} 

namespace Test
variable {S : Test I F} {T : Test J G} {x : Col I F} {y : Col J G}
    {X : Matrix (shape F) h} {Y : Matrix (shape G) l} 
    {s : Mark X} {t : Mark Y} {A : Contraction s} {B : Contraction t}

open SplitColumns
variable {P : Projector F} {g : ℕ}


def verticalCost (p : ℕ) := (1+2^p) * (Projector.constant p * 3^p)

lemma constant_monotone : Monotone Projector.constant := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Projector.constant.eq_2]
  have t : 1 * Projector.constant k ≤ (k+2)*Projector.constant k :=
    Nat.mul_le_mul_right _ (by omega)
  rw [one_mul] at t
  omega

lemma vertical_dominates (e : n ≤ p) :
    (1+1*2^n)*(Projector.constant n * (2+1)^n) ≤ verticalCost p :=
  Nat.mul_le_mul
    (Nat.add_le_add_left (by rw [one_mul];exact Nat.pow_le_pow_right (by decide) e) _)
    (Nat.mul_le_mul (constant_monotone e) (Nat.pow_le_pow_right (by decide) e))

def rises (S : Test I F) (P : Projector F) (p g : ℕ) :=
  ∀ k n, n ≤ p → ∀ a, S.cloud.entry k n a →
    Terms (S.cloud.entry k (n+1)) g (P.K a)

lemma rises_joint (S : Test I F) (T : Test J G) (p : ℕ) :
    (S.joint T).rises (proj F G) p (verticalCost p) := by
  rintro k n e a ⟨_,⟨U,V,x,y,rfl⟩,z⟩
  have f : (proj F G).Controlled (U ×ˢ V) 2 :=
    (Projector.unit_control U).join (Projector.unit_control V)
  exact ((f.K (Terms.single z)).enlarge (vertical_dominates e)).relax
    (fun _ s => ⟨_,⟨U,V,x,y,rfl⟩,s⟩)

lemma v_bound (a : S.rises P p g) (t : n ≤ p) (w : S.list h k n m x) :
    S.list h k (n+1) (m*g) (vertical P h x) := by
  apply w.map
  rintro _ ⟨i,b,j,c,u,e,rfl⟩
  rw [vertical,diag_single,AddMonoidHom.comp_apply]
  exact on_one c (by omega) ((a k j (by omega) b u).signed _)

end Test
end HaefligerThurston.Wall.Tuples
