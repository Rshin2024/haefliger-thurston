import HigherRealBasis

/-!
# Inert coefficients and specialized currents

The coefficient algebra need not be a field, a domain or finite-dimensional.
In particular it can retain the Laurent variables and a fresh current
variable for each ordered exterior slot.
-/

noncomputable section
namespace HaefligerThurston.HigherReal
open Module Matrix MvPolynomial HaefligerThurston.Interpolation

variable {A D L J S : Type} [Fintype D] [CommRing S] [Algebra ℝ S]

omit [Fintype D] in
lemma zero_of_tests {x : S} (hx : ∀ ℓ : Dual ℝ S, ℓ x = 0) : x = 0 := by
  by_contra h
  obtain ⟨ℓ,hℓ⟩ := Projective.exists_dual_eq_one ℝ h
  exact one_ne_zero (hℓ.symm.trans (hx ℓ))

lemma through_dual (M : Matrix L D ℝ) (v : D → S) (ℓ : Dual ℝ S) (i : L) :
    ℓ ((M.map (algebraMap ℝ S) *ᵥ v) i) = (M *ᵥ (ℓ ∘ v)) i := by
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,←Algebra.smul_def,map_smul,
    Function.comp_apply,smul_eq_mul]

namespace Profile
variable [Fintype A] [DecidableEq A] (p : Profile A L J)

/-- Zero as a polynomial with values in S. -/
def vanishes (v : (A → D) → S) : Prop :=
  ∀ y : L → D → ℝ, ∑ i, p.probe y i • v i = 0

def coords : ((A → D) → S) →ₗ[ℝ] (p.Idx D → S) :=
  ((p.B D)ᵀ.map (algebraMap ℝ S)).mulVecLin.restrictScalars ℝ

lemma coords_apply (v : (A → D) → S) :
    p.coords v = (p.B D)ᵀ.map (algebraMap ℝ S) *ᵥ v := rfl

lemma coords_zero (v : (A → D) → S) :
    p.coords v = 0 ↔ p.vanishes v := by
  rw [coords_apply]
  constructor
  · intro h y
    apply zero_of_tests
    intro ℓ
    have hv : (p.B D)ᵀ *ᵥ (ℓ ∘ v) = 0 := by
      funext i
      rw [←through_dual,h]
      exact map_zero _
    have he := (p.kernel_iff _).mp hv y
    simp only [map_sum,map_smul,smul_eq_mul]
    exact he
  · intro h
    funext i
    change _ = (0:S)
    apply zero_of_tests
    intro ℓ
    rw [through_dual]
    have hv : p.invisible (ℓ ∘ v) := by
      intro y
      have he := congrArg ℓ (h y)
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at he
      exact he
    exact congrFun ((p.kernel_iff _).mpr hv) i

variable [DecidableEq D] [Fintype J] [DecidableEq J]

def parameter (z : J → S) : Option J → S
  | none => 1
  | some j => z j

/-- Full-array action, before taking the quotient by monomial relations. -/
def arrayCurrent (z : J → S) (X : Matrix D D ℝ) (a : ℕ) :
    Matrix (A → D) (A → D) S :=
  ∑ j : Option J, (parameter z j)^(a+1) • (p.act {j} X).map (algebraMap ℝ S)

lemma specialize (z : J → S) (X : Matrix D D ℝ) (a : ℕ) :
    (aeval z).mapMatrix (current (family p.slots) X a) =
    ∑ j : Option J, (parameter z j)^(a+1) • (p.rep {j} X).map (algebraMap ℝ S) := by
  rw [current,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : aeval z (point ℝ j) = parameter z j := by
    cases j <;> simp [point,parameter]
  rw [AlgHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _),map_pow,hp]
  congr 1
  ext i k
  simp only [lifted,constantMatrix,family,slots,AlgHom.mapMatrix_apply,
    Matrix.map_apply,Algebra.ofId_apply,AlgHom.commutes]

/-- Left intertwining holds on the entire array, including arbitrary
coefficient lifts of the same polynomial. -/
lemma intertwines (z : J → S) (X : Matrix D D ℝ) (a : ℕ) :
    (p.B D)ᵀ.map (algebraMap ℝ S) * p.arrayCurrent z X a =
      (aeval z).mapMatrix (current (family p.slots) X a) * (p.B D)ᵀ.map (algebraMap ℝ S) := by
  rw [arrayCurrent,specialize,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,←Matrix.map_mul,←Matrix.map_mul,transfer_dual]

lemma equivariant (z : J → S) (X : Matrix D D ℝ) (a : ℕ) (v : (A → D) → S) :
    p.coords (p.arrayCurrent z X a *ᵥ v) =
      (aeval z).mapMatrix (current (family p.slots) X a) *ᵥ p.coords v := by
  rw [coords_apply,coords_apply,mulVec_mulVec,intertwines,mulVec_mulVec]

end Profile
end HaefligerThurston.HigherReal
