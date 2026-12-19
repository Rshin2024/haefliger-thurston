import HigherRealRank
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Homogeneous profiles of ordinary polynomials

The grade of a monomial records total degree separately in each column.
For a fixed grade, choose as many distinguishable positions in each
column as its degree. Every monomial of the grade is represented by a
word on those positions. Choices of the word are immaterial.
-/

noncomputable section
namespace HaefligerThurston.HigherReal
open Module MvPolynomial

variable {A D L S : Type} [Fintype A] [Fintype D] [Fintype L]

abbrev Poly (L D S : Type) [CommRing S] := MvPolynomial (L × D) S

def grade (a : (L × D) →₀ ℕ) (l : L) := ∑ d, a (l,d)

def power (col : A → L) (i : A → D) : (L × D) →₀ ℕ :=
  ∑ a, Finsupp.single (col a,i a) 1

abbrev Positions (k : L → ℕ) := Σ l, Fin (k l)

def degree (k : L → ℕ) : ℕ := Fintype.card (Positions k)

def index (k : L → ℕ) : Fin (degree k) ≃ Positions k :=
  (Fintype.equivFin _).symm

def columns (k : L → ℕ) (a : Fin (degree k)) := (index k a).1

lemma grade_power (k : L → ℕ) (i : Fin (degree k) → D) :
    grade (power (columns k) i) = k := by
  classical
  funext l
  unfold grade power
  simp only [Finsupp.finsetSum_apply,Finsupp.single_apply,Prod.mk.injEq]
  rw [Finset.sum_comm]
  have e (a : Fin (degree k)) :
      (∑ d : D, if columns k a = l ∧ i a = d then (1:ℕ) else 0) =
        if columns k a = l then 1 else 0 := by
    by_cases h : columns k a = l <;> simp [h]
  simp only [e]
  rw [Fintype.sum_equiv (index k) (fun x => if columns k x = l then (1:ℕ) else 0) (fun a => if a.1 = l then (1:ℕ) else 0)
    (fun _ => rfl),Fintype.sum_sigma]
  rw [Finset.sum_eq_single l]
  · simp
  · intro j _ hj; simp [hj]
  · simp

def splitIndex (a : (L × D) →₀ ℕ) :
    Fin (degree (grade a)) ≃ Σ l, Σ d, Fin (a (l,d)) :=
  (index (grade a)).trans (Equiv.sigmaCongrRight fun l =>
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma,grade])).symm)

lemma realize_power (a : (L × D) →₀ ℕ) :
    ∃ i : Fin (degree (grade a)) → D, power (columns (grade a)) i = a := by
  classical
  refine ⟨fun j => (splitIndex a j).2.1,?_⟩
  unfold power
  rw [Fintype.sum_equiv (splitIndex a) (fun j => Finsupp.single (columns (grade a) j,(splitIndex a j).2.1) (1:ℕ)) (fun j => Finsupp.single (j.1,j.2.1) (1:ℕ))
    (fun j => rfl),Fintype.sum_sigma]
  ext ⟨l,d⟩
  simp only [Fintype.sum_sigma,Finsupp.finsetSum_apply,Finsupp.single_apply,Prod.mk.injEq]
  simp [ite_and]

lemma word_exists (k : L → ℕ) (a : (L × D) →₀ ℕ) (ha : grade a = k) :
    ∃ i : Fin (degree k) → D, power (columns k) i = a := by
  subst k
  exact realize_power a

variable [CommRing S]

def word (col : A → L) (i : A → D) : Poly L D S :=
  ∏ a, X (col a,i a)

omit [Fintype L] [Fintype D] in
lemma word_monomial (col : A → L) (i : A → D) :
    (word col i : Poly L D S) = monomial (power col i) 1 := by
  unfold word power
  rw [monomial_sum_one]
  rfl

variable [DecidableEq A]

def expand (col : A → L) : ((A → D) → S) →ₗ[S] Poly L D S where
  toFun v := ∑ i, v i • word col i
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' t v := by simp [Finset.smul_sum,smul_smul]

omit [Fintype L] in
lemma expand_formula (col : A → L) (v : (A → D) → S) :
    expand col v = ∑ i, C (v i) * word col i := by
  simp only [expand,LinearMap.coe_mk,AddHom.coe_mk,C_mul']

omit [Fintype L] in
lemma expand_power (col : A → L) (v : (A → D) → S) :
    expand col v = ∑ i, monomial (power col i) (v i) := by
  rw [expand_formula]
  simp only [word_monomial,C_mul_monomial,mul_one]

omit [Fintype L] in
lemma expand_single [DecidableEq D] (col : A → L) (i : A → D) (a : S) :
    expand col (Pi.single i a) = monomial (power col i) a := by
  rw [expand_power,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

omit [Fintype L] in
lemma expand_vanishes [Algebra ℝ S] [IsDomain S] {U : Type} (p : Profile A L U)
    (v : (A → D) → S) : expand p.col v = 0 ↔ p.vanishes v := by
  have eval_real (y : L → D → ℝ) :
      eval (fun j => algebraMap ℝ S (y j.1 j.2)) (expand p.col v) =
      ∑ i, p.probe y i • v i := by
    rw [expand_formula,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [word,Profile.probe,map_mul,map_prod,eval_C,eval_X,Algebra.smul_def]
    rw [mul_comm]
  constructor
  · intro h y
    rw [←eval_real,h,map_zero]
  · intro h
    apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap ℝ S))
      (fun _ => Set.infinite_range_of_injective (algebraMap ℝ S).injective)
    intro x hx
    choose f hf using fun j => hx j (Set.mem_univ _)
    have he : x = (fun j => algebraMap ℝ S (f (j.1,j.2))) :=
      funext fun j => (hf j).symm
    rw [he,map_zero]
    exact (eval_real (fun l d => f (l,d))).trans (h _)


variable [DecidableEq D]

/-- Choose one lift for each monomial of grade k, extending linearly. -/
def lift (k : L → ℕ) :
    Poly L D S →ₗ[S] ((Fin (degree k) → D) → S) :=
  (basisMonomials _ S).constr S fun a =>
    if h : grade a = k then Pi.single (word_exists k a h).choose 1 else 0

def slice (k : L → ℕ) : Poly L D S →ₗ[S] Poly L D S :=
  (expand (columns k)).comp (lift k)

lemma slice_monomial (k : L → ℕ) (a : (L × D) →₀ ℕ) (c : S) :
    slice k (monomial a c) = if grade a = k then monomial a c else 0 := by
  have h : monomial a c = c • (basisMonomials (L × D) S) a := by
    rw [coe_basisMonomials,←map_smul,smul_eq_mul,mul_one]
  conv_lhs => rw [h]
  rw [map_smul,slice,LinearMap.comp_apply,lift,Basis.constr_basis]
  by_cases ha : grade a = k
  · rw [dite_eq_left ha,expand_single,(word_exists k a ha).choose_spec,
      ←map_smul,smul_eq_mul,mul_one,ite_eq_left ha]
  · rw [dite_eq_right ha,map_zero,smul_zero,ite_eq_right ha]

lemma slice_expand (k t : L → ℕ) (v : (Fin (degree t) → D) → S) :
    slice k (expand (columns t) v) = if t=k then expand (columns t) v else 0 := by
  rw [expand_power,map_sum]
  by_cases h : t=k <;> simp only [slice_monomial,grade_power,h,ite_true,ite_false,
    Finset.sum_const_zero]

lemma coeff_slice (k : L → ℕ) (p : Poly L D S) (a : (L × D) →₀ ℕ) :
    coeff a (slice k p) = if grade a = k then coeff a p else 0 := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum,coeff_sum,Finset.sum_eq_single a]
  · rw [slice_monomial]
    split <;> simp
  · intro b _ hb
    rw [slice_monomial]
    split <;> simp [hb]
  · intro h
    rw [slice_monomial]
    have he : coeff a p = 0 := not_not.mp (mt mem_support_iff.mpr h)
    simp [he]

lemma slice_finite (p : Poly L D S) :
    ∃ s : Finset (L → ℕ), ∀ k ∉ s, slice k p = 0 := by
  refine ⟨p.support.image grade,fun k hk => ?_⟩
  apply MvPolynomial.ext
  intro a
  rw [coeff_slice,coeff_zero]
  split
  · rename_i h
    exact not_not.mp (fun e => hk (Finset.mem_image.mpr ⟨a,mem_support_iff.mpr e,h⟩))
  · rfl

lemma slice_detect (p : Poly L D S) (h : ∀ k, slice k p = 0) : p = 0 := by
  apply MvPolynomial.ext
  intro a
  have e := coeff_slice (grade a) p a
  rw [h,ite_eq_left rfl] at e
  exact e.symm

end HaefligerThurston.HigherReal
