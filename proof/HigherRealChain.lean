import HigherRealAmbient

/-!
# The ambient rank criterion for cycles and boundaries

Use the whole polynomial ring as the space on which the Weyl operations
are defined. Only its two subspaces Z and B come from the differential.
Hence no splitting onto chains is needed, even as a module for the
coordinates. This also avoids any need to commute quotients and homology.
-/

noncomputable section
namespace HaefligerThurston.HigherReal.Ambient
open Matrix Module MvPolynomial HaefligerThurston.Rank

variable {R J S : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    [CommRing S] [Algebra ℝ S] {i k : ℕ}
    (slot : J → Fin k) (z : Fin i → S)
    (Z B : Submodule ℝ (Full R J S i k))

/-- The chain conditions on two subspaces of the polynomial ring.
The current exponent is e+1. -/
structure Conditions : Prop where
  chain : B ≤ Z
  coord_cyc : ∀ a b, Stable (coord a b) Z
  coord_bnd : ∀ a b, Stable (coord a b) B
  deriv_cyc : ∀ a b, Stable (deriv slot a b) Z
  deriv_bnd : ∀ a b, Stable (deriv slot a b) B
  cartan : ∀ v ∈ Z, ∀ a b e,
    theta z a b e v + (∑ c, deriv slot b c (coord a c v)) ∈ B

namespace Conditions
variable {Z B slot z} (H : Conditions slot z Z B)

omit [DecidableEq J] in
include H in
lemma theta_cyc (a b : R) (e : ℕ) : Stable (theta z a b e) Z := by
  intro v hv
  have h : ∑ c, deriv slot b c (coord a c v) ∈ Z :=
    Z.sum_mem fun c _ => H.deriv_cyc _ _ (H.coord_cyc _ _ hv)
  exact (Z.add_mem_iff_left h).mp (H.chain (H.cartan v hv a b e))

omit [DecidableEq J] in
include H in
lemma theta_bnd (a b : R) (e : ℕ) : Stable (theta z a b e) B := by
  intro v hv
  have h : ∑ c, deriv slot b c (coord a c v) ∈ B :=
    B.sum_mem fun c _ => H.deriv_bnd _ _ (H.coord_bnd _ _ hv)
  exact (B.add_mem_iff_left h).mp (H.cartan v (H.chain hv) a b e)

/-- All Weyl equations are proved for the ambient polynomial operators. -/
def weyl (H : Conditions slot z Z B) :
    Weyl R J (MvPolynomial (R × J) ℝ) (Full R J S i k) where
  B := B
  Z := Z
  φ := coeff
  y a c := X (a,c)
  deriv := deriv slot
  theta := theta z
  coord_cyc := coeff_stable Z H.coord_cyc
  coord_bnd := coeff_stable B H.coord_bnd
  deriv_bnd := H.deriv_bnd
  theta_cyc := H.theta_cyc
  theta_bnd := H.theta_bnd
  right a b c d v := by simp only [coeff_X];exact right slot a b c d v
  action a b e t c v := by simp only [coeff_X];exact action z _ _ _ _ _ _
  same_column _ _ _ ha hc := same_column z ha hc 0 0
  nil _ _ h := nil z h 0
  cartan v hv a b e := by simp only [coeff_X];exact H.cartan v hv a b e

variable [IsDomain S]

/-- The symbol map on the enlarged ambient space is the identity. -/
def identitySymbols : H.weyl.FullSymbols i where
  S := S
  k := k
  parameter := z
  symbol := LinearMap.id
  recover := LinearMap.id
  left _ := rfl
  right t b f := by
    change f * X (coordinate b,t) = coeff (X (t,b)) f
    rw [coeff_X,coord_apply,mul_comm]
  action X e v := by
    change H.weyl.allRows X e v = _
    simp only [Weyl.allRows,LinearMap.sum_apply,LinearMap.smul_apply,weyl,theta_apply,
      LinearMap.id_apply]
    exact Current.all_units _ _ _ _ _ _

/-- No further rank, tensor or finite-support assumptions. -/
theorem exact (H : Conditions slot z Z B) (h : Fintype.card J + i < Fintype.card R) :
    Z ≤ B := Weyl.exact_of_full_symbols h H.identitySymbols

end Conditions

/-- Apply directly to an injective linear expansion of chains. Only
the images of cycles and boundaries need satisfy the chain equations. -/
theorem exact_via [IsDomain S] {M : Type} [AddCommGroup M] [Module ℝ M]
    (encode : M →ₗ[ℝ] Full R J S i k) (inj : Function.Injective encode)
    (cycles boundaries : Submodule ℝ M)
    (H : Conditions slot z (cycles.map encode) (boundaries.map encode))
    (h : Fintype.card J + i < Fintype.card R) : cycles ≤ boundaries := by
  intro v hv
  obtain ⟨w,hw,he⟩ := H.exact h (show encode v ∈ cycles.map encode from ⟨v,hv,rfl⟩)
  exact inj he ▸ hw

end HaefligerThurston.HigherReal.Ambient
