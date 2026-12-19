import HigherRealGrading
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Current operators on the actual commutative polynomial ring

For a matrix X acting on variables, send variable k to the formal linear
combination with coefficients from column k. Extend as an S-derivation.
A product over ordered positions then obeys the tensor rule, even when
some positions are equal as variables.
-/

noncomputable section
namespace HaefligerThurston.HigherReal
open Matrix Module MvPolynomial

variable {A D L S U : Type} [CommRing S]

lemma deriv_prod {R : Type} [CommRing R] [Algebra S R] [DecidableEq A]
    (d : Derivation S R R) (s : Finset A) (f : A → R) :
    d (∏ a ∈ s, f a) = ∑ a ∈ s, (∏ b ∈ s.erase a, f b) * d (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [Derivation.map_one_eq_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Derivation.leibniz,Finset.sum_insert ha,
      Finset.erase_insert ha,smul_eq_mul,smul_eq_mul,add_comm,ih,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have h : a ≠ b := fun e => ha (e.symm ▸ hb)
    rw [Finset.erase_insert_of_ne h,Finset.prod_insert (fun e => ha (Finset.mem_of_mem_erase e)),
      mul_assoc]

variable [Algebra ℝ S] [Fintype D] [Fintype A] [DecidableEq A] [DecidableEq D]

lemma pos_map_apply (a : A) (M : Matrix D D ℝ) (v : (A → D) → S) (i : A → D) :
    ((atPos a M).map (algebraMap ℝ S) *ᵥ v) i =
      ∑ k, algebraMap ℝ S (M (i a) k) * v (Function.update i a k) := by
  apply sub_eq_zero.mp
  apply zero_of_tests
  intro ℓ
  rw [map_sub,through_dual,pos_apply,map_sum]
  simp only [←Algebra.smul_def,map_smul,smul_eq_mul,Function.comp_apply,sub_self]

/-- The formal action on one variable. -/
def variableAction (Z : L → Matrix D D ℝ) (j : L × D) : Poly L D S :=
  ∑ k : D, algebraMap ℝ (Poly L D S) (Z j.1 k j.2) * X (j.1,k)

/-- Leibniz extension, with inert coefficients in S. -/
def derive (Z : L → Matrix D D ℝ) : Derivation S (Poly L D S) (Poly L D S) :=
  MvPolynomial.mkDerivation S (variableAction Z)

lemma pos_word (col : A → L) (a : A) (Z : L → Matrix D D ℝ) (i : A → D) :
    (((atPos a (Z (col a)))ᵀ).map (algebraMap ℝ (Poly L D S)) *ᵥ word col) i =
    (∏ b ∈ Finset.univ.erase a, X (col b,i b)) * variableAction Z (col a,i a) := by
  have step (k : D) : (word col (Function.update i a k) : Poly L D S) =
      (∏ b ∈ Finset.univ.erase a, X (col b,i b)) * X (col a,k) := by
    unfold word
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ a),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
  rw [←pos_transpose,pos_map_apply]
  simp only [step,variableAction,transpose_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma tensor_word (col : A → L) (Z : L → Matrix D D ℝ) (i : A → D) :
    (((tensor col Z)ᵀ).map (algebraMap ℝ (Poly L D S)) *ᵥ word col) i =
      derive Z (word col i) := by
  have h : ((tensor col Z)ᵀ).map (algebraMap ℝ (Poly L D S)) =
      ∑ a, (atPos a (Z (col a)))ᵀ.map (algebraMap ℝ (Poly L D S)) := by
    ext j k
    simp only [tensor,LinearMap.coe_mk,AddHom.coe_mk,Matrix.map_apply,
      transpose_apply,Matrix.sum_apply,map_sum]
  rw [h,Matrix.sum_mulVec,Finset.sum_apply]
  conv_rhs => rw [word,deriv_prod]
  simp only [pos_word,derive,MvPolynomial.mkDerivation_X]

omit [DecidableEq D] in
lemma expand_matrix (col : A → L) (v : (A → D) → S) (M : Matrix (A → D) (A → D) ℝ) :
    expand col (M.map (algebraMap ℝ S) *ᵥ v) =
    ∑ i, C (v i) * ((Mᵀ.map (algebraMap ℝ (Poly L D S)) *ᵥ word col) i) := by
  rw [expand_formula]
  have hs (x : ℝ) : algebraMap ℝ (Poly L D S) x = C (algebraMap ℝ S x) :=
    IsScalarTower.algebraMap_apply ℝ S (Poly L D S) x
  simp only [mulVec,dotProduct,Matrix.map_apply,transpose_apply,map_sum,map_mul,hs,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma expand_tensor (col : A → L) (v : (A → D) → S) (Z : L → Matrix D D ℝ) :
    expand col ((tensor col Z).map (algebraMap ℝ S) *ᵥ v) =
      derive Z (expand col v) := by
  rw [expand_matrix,expand_formula,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensor_word,Derivation.leibniz,MvPolynomial.derivation_C,smul_zero,add_zero,smul_eq_mul]



variable [DecidableEq U]

/-- All active labels use the appropriate standard or dual action. -/
def matrices (std : L → Bool) (owner : L → Option U) (j : Option U)
    (X : Matrix D D ℝ) (l : L) := if owner l = j then frame (std l) X else 0

def polynomialSlot (std : L → Bool) (owner : L → Option U) (j : Option U)
    (X : Matrix D D ℝ) : Poly L D S →ₗ[S] Poly L D S :=
  (derive (matrices std owner j X)).toLinearMap -
    algebraMap ℝ S (if none = j then X.trace else 0) • LinearMap.id

lemma expand_slot (p : Profile A L U) (v : (A → D) → S) (j : Option U) (X : Matrix D D ℝ) :
    expand p.col ((p.act {j} X).map (algebraMap ℝ S) *ᵥ v) =
      polynomialSlot p.std p.owner j X (expand p.col v) := by
  have e : (p.act {j} X).map (algebraMap ℝ S) =
      (tensor p.col (matrices p.std p.owner j X)).map (algebraMap ℝ S) -
        algebraMap ℝ S (if none = j then X.trace else 0) • 1 := by
    have he : p.localFrame {j} X = matrices p.std p.owner j X := by
      funext l
      simp [Profile.localFrame,matrices]
    simp only [Profile.act_apply,Finset.mem_singleton,Profile.raw,LinearMap.comp_apply,he]
    ext a b
    simp only [Matrix.map_apply,Matrix.sub_apply,map_sub,Matrix.smul_apply,smul_eq_mul,
      map_mul,Matrix.one_apply,apply_ite (algebraMap ℝ S),map_one,map_zero]
  rw [e,sub_mulVec,smul_mulVec,one_mulVec,map_sub,map_smul,expand_tensor]
  rfl

variable [Fintype U]

/-- This operator does not involve a choice of basis or degree profile. -/
def polynomialCurrent (std : L → Bool) (owner : L → Option U) (z : U → S)
    (X : Matrix D D ℝ) (e : ℕ) : Poly L D S →ₗ[S] Poly L D S :=
  ∑ j : Option U, (Profile.parameter z j)^(e+1) • polynomialSlot std owner j X

lemma expand_current (p : Profile A L U) (v : (A → D) → S)
    (z : U → S) (X : Matrix D D ℝ) (e : ℕ) :
    expand p.col (p.arrayCurrent z X e *ᵥ v) =
      polynomialCurrent p.std p.owner z X e (expand p.col v) := by
  simp only [Profile.arrayCurrent,polynomialCurrent,Matrix.sum_mulVec,smul_mulVec,
    map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,expand_slot]

variable [Fintype L]

lemma slice_current (k : L → ℕ) (std : L → Bool) (owner : L → Option U)
    (z : U → S) (X : Matrix D D ℝ) (e : ℕ) (f : Poly L D S) :
    slice k (polynomialCurrent std owner z X e f) =
      polynomialCurrent std owner z X e (slice k f) := by
  rw [f.as_sum,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨i,hi⟩ := realize_power a
  let p : Profile (Fin (degree (grade a))) L U := ⟨columns (grade a),std,owner⟩
  let v : (Fin (degree (grade a)) → D) → S := Pi.single i (coeff a f)
  have h : monomial a (coeff a f) = expand p.col v := by
    unfold v
    rw [expand_single]
    exact congrArg (fun b => monomial b (coeff a f)) hi.symm
  rw [slice_monomial,h]
  change slice k (polynomialCurrent p.std p.owner z X e (expand p.col v)) = _
  rw [←expand_current]
  change slice k (expand (columns (grade a)) _) = _
  rw [slice_expand]
  by_cases ha : grade a = k
  · rw [ite_eq_left ha,ite_eq_left ha]
    exact expand_current p v z X e
  · rw [ite_eq_right ha,ite_eq_right ha,map_zero]

end HaefligerThurston.HigherReal
