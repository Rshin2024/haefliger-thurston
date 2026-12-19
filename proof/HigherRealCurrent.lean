import HigherReal
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Polynomial currents on the ambient chain symbols

Separating out the trace leaves an ordinary derivation. We verify the
matrix-unit formulas on actual variables, so the statements continue to
hold on the entire polynomial ring irrespective of the image of chains.
-/

noncomputable section
namespace HaefligerThurston.HigherReal.Current
open Matrix MvPolynomial Module

variable {D S L U : Type} [Fintype D]
    [CommRing S] [Algebra ℝ S] [Fintype U] [DecidableEq U]
    (std : L → Bool) (owner : L → Option U) (z : U → S)

def differential (M : Matrix D D ℝ) (e : ℕ) :
    Derivation S (Poly L D S) (Poly L D S) :=
  ∑ j : Option U, (Profile.parameter z j)^(e+1) • derive (matrices std owner j M)

lemma diff_apply (M : Matrix D D ℝ) (e : ℕ) (f : Poly L D S) :
    differential std owner z M e f =
      ∑ j : Option U, (Profile.parameter z j)^(e+1) • derive (matrices std owner j M) f := by
  let ev : Derivation S (Poly L D S) (Poly L D S) →+ Poly L D S :=
    { toFun := fun d => d f
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum ev (fun j => (Profile.parameter z j)^(e+1) • derive (matrices std owner j M))
    Finset.univ

lemma polynomial_formula (M : Matrix D D ℝ) (e : ℕ) (f : Poly L D S) :
    polynomialCurrent std owner z M e f = differential std owner z M e f - M.trace • f := by
  rw [diff_apply]
  simp only [polynomialCurrent,polynomialSlot,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,LinearMap.id_apply,smul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Fintype.sum_option]
  simp [Profile.parameter]

lemma diff_X (M : Matrix D D ℝ) (e : ℕ) (l : L) (t : D) :
    differential std owner z M e (X (l,t)) =
    (Profile.parameter z (owner l))^(e+1) •
      variableAction (fun q => frame (std q) M) (l,t) := by
  rw [diff_apply,Finset.sum_eq_single (owner l)]
  · simp [derive,mkDerivation_X,variableAction,matrices]
  · intro j _ hj
    simp [derive,mkDerivation_X,variableAction,matrices,hj.symm]
  · simp

lemma diff_add (M N : Matrix D D ℝ) (e : ℕ) :
    differential std owner z (M+N) e =
      differential std owner z M e + differential std owner z N e := by
  apply MvPolynomial.derivation_ext
  rintro ⟨l,t⟩
  rw [Derivation.add_apply,diff_X,diff_X,diff_X]
  simp only [variableAction,map_add,Matrix.add_apply,add_mul,Finset.sum_add_distrib,smul_add]

lemma diff_smul (a : ℝ) (M : Matrix D D ℝ) (e : ℕ) :
    differential std owner z (a • M) e = a • differential std owner z M e := by
  apply MvPolynomial.derivation_ext
  rintro ⟨l,t⟩
  rw [Derivation.smul_apply,diff_X,diff_X,smul_comm a]
  congr 1
  unfold variableAction
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [map_smul,Matrix.smul_apply,smul_eq_mul,map_mul,Algebra.smul_def,mul_assoc]

def inMatrix (e : ℕ) (f : Poly L D S) : Matrix D D ℝ →ₗ[ℝ] Poly L D S where
  toFun M := polynomialCurrent std owner z M e f
  map_add' M N := by
    rw [polynomial_formula,diff_add,Derivation.add_apply,trace_add,add_smul,
      polynomial_formula,polynomial_formula]
    abel
  map_smul' a M := by
    rw [polynomial_formula,diff_smul,Derivation.smul_apply,trace_smul,smul_eq_mul,
      polynomial_formula,RingHom.id_apply,smul_sub,smul_smul]

variable [DecidableEq D]

abbrev unit (a b : D) := Matrix.single a b (1:ℝ)

lemma all_units (M : Matrix D D ℝ) (e : ℕ) (f : Poly L D S) :
    ∑ a, ∑ b, M a b • polynomialCurrent std owner z (unit a b) e f =
      polynomialCurrent std owner z M e f := by
  have he : M = ∑ a, ∑ b, M a b • unit a b := by
    simp only [unit,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single M
  have eq := congrArg (inMatrix std owner z e f) he
  simp only [map_sum,map_smul] at eq
  exact eq.symm

lemma diff_unit (a b : D) (e : ℕ) (l : L) (t : D) :
    differential std owner z (unit a b) e (X (l,t)) =
    (Profile.parameter z (owner l))^(e+1) •
      (if std l then (if b = t then X (l,a) else 0)
       else (if a = t then -X (l,b) else 0)) := by
  rw [diff_X]
  congr 1
  cases hl : std l
  · by_cases ha : a=t
    · simp [variableAction,frame,hl,unit,Matrix.single_apply,ha]
    · simp [variableAction,frame,hl,unit,ha]
  · by_cases hb : b=t
    · simp [variableAction,frame,hl,unit,Matrix.single_apply,hb]
    · simp [variableAction,frame,hl,unit,hb]

lemma offDiagonal {a b : D} (h : a ≠ b) (e : ℕ) (f : Poly L D S) :
    polynomialCurrent std owner z (unit a b) e f = differential std owner z (unit a b) e f := by
  rw [polynomial_formula]
  have hz : (unit a b).trace = 0 := by
    simp [Matrix.trace,unit,h]
  rw [hz,zero_smul,sub_zero]


lemma diff_mutual_zero {a b c : D} (ha : a ≠ b) (hc : c ≠ b)
    (e e' : ℕ) (x : L × D) :
    differential std owner z (unit a b) e (differential std owner z (unit c b) e' (X x)) = 0 := by
  obtain ⟨l,t⟩ := x
  rw [diff_unit,Derivation.map_smul]
  cases h : std l
  · by_cases ht : c=t <;> simp [ht,diff_unit,h,ha]
  · by_cases ht : b=t
    · subst t; simp [diff_unit,h,hc.symm]
    · simp [ht]

lemma diff_commute {a b c : D} (ha : a ≠ b) (hc : c ≠ b)
    (e e' : ℕ) (f : Poly L D S) :
    differential std owner z (unit a b) e (differential std owner z (unit c b) e' f) =
      differential std owner z (unit c b) e' (differential std owner z (unit a b) e f) := by
  induction f using MvPolynomial.induction_on with
  | C t => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f x hf =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,hf,
      diff_mutual_zero std owner z ha hc,diff_mutual_zero std owner z hc ha]
    ring

section General

variable {B I : Type} [CommRing B] [Algebra S B] (d : Derivation S B B)

omit [Algebra ℝ S] in
lemma iterate_mul (x : B) (hx : d (d x) = 0) (f : B) (n : ℕ) :
    d^[n+1] (f*x) = d^[n+1] f * x + (n+1) • (d^[n] f * d x) := by
  induction n with
  | zero => simp [Derivation.leibniz];ring
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n+1),ih,map_add,map_nsmul,
      Derivation.leibniz,Derivation.leibniz,hx,←Function.iterate_succ_apply' d n f,
      ←Function.iterate_succ_apply' d (n+1) f,succ_nsmul _ (n+1)]
    simp only [smul_eq_mul,mul_zero,zero_add]
    ring

omit [Algebra ℝ S] in
lemma nil_of_generator (D : Derivation S (MvPolynomial I S) (MvPolynomial I S))
    (h : ∀ x, D (D (X x)) = 0) (f : MvPolynomial I S) :
    ∃ n : ℕ, D^[n] f = 0 := by
  induction f using MvPolynomial.induction_on with
  | C t => exact ⟨1,derivation_C _ _⟩
  | add f g hf hg =>
    obtain ⟨m,hm⟩ := hf
    obtain ⟨n,hn⟩ := hg
    let L := D.toLinearMap
    have h1 : (L^m) f = 0 := by rw [End.coe_pow];exact hm
    have h2 : (L^n) g = 0 := by rw [End.coe_pow];exact hn
    refine ⟨m+n,?_⟩
    change L^[m+n] (f+g) = 0
    rw [←End.coe_pow,map_add,pow_add,End.mul_apply,End.mul_apply,h2,map_zero,add_zero,
      ←End.mul_apply,←pow_add,add_comm,pow_add,End.mul_apply,h1,map_zero]
  | mul_X f x hf =>
    obtain ⟨n,hn⟩ := hf
    exact ⟨n+1,by rw [iterate_mul D _ (h x),Function.iterate_succ_apply',hn,map_zero,
      zero_mul,zero_mul,smul_zero,add_zero]⟩

end General

lemma diff_nil {a b : D} (h : a ≠ b) (e : ℕ) (f : Poly L D S) :
    ∃ n : ℕ, (differential std owner z (unit a b) e)^[n] f = 0 :=
  nil_of_generator _ (diff_mutual_zero std owner z h h e e) f

end HaefligerThurston.HigherReal.Current
