import SharpInvariant
import WeightedCEHigh

/-!
# Independence of the two input exponents at the sharp lower bound
-/
namespace HaefligerThurston.Sharp
open HaefligerThurston.WeightedCE
variable {ι A M : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  [AddCommGroup M] [Module ℚ M] {C : Chart ι A} {S T : Submodule ℚ (ι → A)}
  {q : ℕ} {B : ℕ → ℕ → Pairing ι A M}
local notation "⟪" X ", " Y "⟫" => vfBracket C X Y

structure Region (C : Chart ι A) (T : Submodule ℚ (ι → A)) : Prop extends Supported C T where
  coord : ∀ X ∈ T, ∀ i, C.coord i • X ∈ T

structure Collar (C : Chart ι A) (T S : Submodule ℚ (ι → A)) where
  inner : Region C T
  outer : Region C S
  sub : T ≤ S
  cut : (ι → A) →ₗ[ℚ] (ι → A)
  support : ∀ P, cut P ∈ S
  id : ∀ X ∈ T, cut X = X
  action : ∀ P X, X ∈ T → vfBracket C (cut P) X = vfBracket C P X

theorem Collar.generates (c : Collar C T S) : T ≤ derived C S := by
  intro X hx
  have e (P : ι → A) (Y : ι → A) (hy : Y ∈ T) :
      ⟪P,Y⟫ ∈ derived C S :=
    Submodule.subset_span ⟨c.cut P,c.support P,Y,c.sub hy,c.action _ _ hy⟩
  rw [← (derived C S).smul_mem_iff (show ((Fintype.card ι + 1 : ℕ) : ℚ) ≠ 0 by positivity),
      Nat.cast_smul_eq_nsmul,euler_split C]
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => e _ _ (c.inner.coord X hx i))
    (e _ _ hx)

structure Laws (C : Chart ι A) (S : Submodule ℚ (ι → A))
    (B : ℕ → ℕ → Pairing ι A M) (q : ℕ) : Prop where
  alt : Skew B
  law : RestrictedLaw C S B q

namespace Laws
variable [Nontrivial ι] (h : Laws C S B q) (c : Collar C T S)
include h c

lemma high_left {m a b : ℕ} (ha : 2*q ≤ a) (hb : q ≤ b) (sum : a+b=m)
    {X Y : ι → A} (hx : X ∈ T) (hy : Y ∈ T) :
    B a b X Y = B (m-q) q X Y := by
  have he := endpoint h.law h.alt c.outer.toSupported c.inner.toSupported c.sub c.generates
    (b-q) a ha hx hy
  rw [show a+(b-q)=m-q from by omega,show q+(b-q)=b from by omega] at he
  exact he.symm

lemma total_skew {m : ℕ} (hm : 4*q ≤ m)
    {X Y : ι → A} (hx : X ∈ T) (hy : Y ∈ T) :
    B (m-q) q X Y = -B (m-q) q Y X := by
  have a := h.high_left c (a:=2*q) (b:=m-2*q) le_rfl (by omega)
    (m:=m) (by omega) hx hy
  have b := h.high_left c (a:=m-2*q) (b:=2*q) (by omega) (by omega)
    (m:=m) (by omega) hy hx
  rw [←a,←b,h.alt]

theorem common {m a b : ℕ} (hm : 4*q ≤ m) (ha : q ≤ a) (hb : q ≤ b) (sum : a+b=m)
    {X Y : ι → A} (hx : X ∈ T) (hy : Y ∈ T) :
    B a b X Y = B (m-q) q X Y := by
  by_cases he : 2*q ≤ a
  · exact h.high_left c he hb sum hx hy
  rw [h.alt, h.high_left c (m:=m) (by omega : 2*q ≤ b) ha (by omega) hy hx]
  exact (h.total_skew c hm hx hy).symm
end Laws

end HaefligerThurston.Sharp
