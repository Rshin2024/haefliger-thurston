import HigherRealLaurentOps

/-! Support ideals, plateaus and linear retractions that respect the
Laurent lower edges. The projection is used only to define a chain
map on a larger ambient vector space. -/
noncomputable section
namespace HaefligerThurston.WeightedJets
open Module LaurentPolynomial

variable {A R : Type} [CommRing A] [Algebra ℚ A] (I : Ideal A)

def seriesSpace : Submodule ℚ (Series A) :=
  Submodule.span ℚ {x | ∃ n : ℤ, ∃ a ∈ I, term n a = x}

lemma term_mem {a : A} (ha : a ∈ I) (n : ℤ) : term n a ∈ seriesSpace I :=
  Submodule.subset_span ⟨n,a,ha,rfl⟩

lemma series_mul (f : Series A) {x : Series A} (hx : x ∈ seriesSpace I) :
    f*x ∈ seriesSpace I := by
  induction f using induction with
  | add _ _ h k => rw [add_mul];exact Submodule.add_mem _ h k
  | one n a =>
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨m,b,hb,rfl⟩ := h
      rw [term_mul]
      exact term_mem I (I.mul_mem_left _ hb) _
    | zero => rw [mul_zero];exact Submodule.zero_mem _
    | add _ _ _ _ h k => rw [mul_add];exact Submodule.add_mem _ h k
    | smul _ _ _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h

def seriesIdeal : Ideal (Series A) where
  carrier := seriesSpace I
  add_mem' := (seriesSpace I).add_mem
  zero_mem' := (seriesSpace I).zero_mem
  smul_mem' f _ h := series_mul I f h

lemma seriesIdeal_iff (p : Series A) :
    p ∈ seriesIdeal I ↔ ∀ n : ℤ, p.coeff n ∈ I := by
  change p ∈ seriesSpace I ↔ _
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨n,a,ha,rfl⟩ := h
      intro m
      change (Finsupp.single n a : ℤ →₀ A) m ∈ I
      by_cases e : m=n
      · subst m;simpa using ha
      · simp [e]
    | zero => simp
    | add _ _ _ _ h k =>
      intro n
      rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
      exact I.add_mem (h n) (k n)
    | smul c _ _ h =>
      intro n
      rw [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,Algebra.smul_def]
      exact I.mul_mem_left _ (h n)
  · intro h
    have he : p = ∑ n ∈ p.coeff.support, term n (p.coeff n) := by
      apply LaurentPolynomial.ext
      intro a
      rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,Finset.sum_eq_single a]
      · exact (Finsupp.single_eq_same).symm
      · intro b _ hb
        exact Finsupp.single_eq_of_ne hb.symm
      · intro he
        exact (Finsupp.single_eq_same.trans (Finsupp.notMem_support_iff.mp he))
    rw [he]
    exact Submodule.sum_mem _ fun n _ => term_mem I (h n) n

lemma series_mono {I K : Ideal A} (h : I ≤ K) : seriesIdeal I ≤ seriesIdeal K :=
  fun p hp => (seriesIdeal_iff K p).mpr (fun n => h ((seriesIdeal_iff I p).mp hp n))

def series_plateau {I K : Ideal A} (h : Jets.Plateau I K) :
    Jets.Plateau (seriesIdeal I) (seriesIdeal K) where
  u := C h.u
  outer := term_mem K h.outer 0
  inner p hp := by
    change p ∈ seriesSpace I at hp
    induction hp using Submodule.span_induction with
    | mem _ e => obtain ⟨n,a,ha,rfl⟩ := e;rw [const_term,h.inner a ha]
    | zero => rw [mul_zero]
    | add _ _ _ _ h k => rw [mul_add,h,k]
    | smul _ _ _ h => rw [mul_smul_comm,h]

def supported := (seriesIdeal I).restrictScalars ℚ

lemma chooseProjection : ∃ f : End ℚ A, (∀ x, f x ∈ I) ∧ ∀ x ∈ I, f x=x := by
  let U := I.restrictScalars ℚ
  obtain ⟨V,h⟩ := U.exists_isCompl
  refine ⟨U.subtype.comp (U.projectionOnto V h),fun x => (U.projectionOnto V h x).property,?_⟩
  intro x hx
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_left h (⟨x,hx⟩ : U))

def retract : Series A →ₗ[ℚ] supported I :=
  (onCoeff (chooseProjection I).choose).codRestrict (supported I) (by
    intro p
    induction p using induction with
    | add _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
    | one n a =>
      rw [onCoeff_term]
      exact term_mem I ((chooseProjection I).choose_spec.1 a) n)

lemma retract_fixed {p : Series A} (hp : p ∈ seriesIdeal I) : (retract I p).val = p := by
  change onCoeff _ p = p
  change p ∈ seriesSpace I at hp
  induction hp using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨n,a,ha,rfl⟩ := e
    rw [onCoeff_term,(chooseProjection I).choose_spec.2 a ha]
  | zero => rw [map_zero]
  | add _ _ _ _ h k => rw [map_add,h,k]
  | smul _ _ _ h => rw [map_smul,h]

lemma retract_lower {p : Series A} {r : ℤ} (hp : p ∈ lower A r) :
    (retract I p).val ∈ lower A r := lower_map _ hp

omit [Algebra ℚ A] in
def annihilator {D : Type} [CommRing D] (K : Ideal D) : Ideal D where
  carrier := {x | ∀ y ∈ K, x*y = 0}
  zero_mem' _ _ := zero_mul _
  add_mem' := fun h k y hy => by rw [add_mul,h y hy,k y hy,zero_add]
  smul_mem' r _ h y hy := by rw [smul_eq_mul,mul_assoc,h y hy,mul_zero]

variable [DecidableEq R] {B : Chart R A}

lemma series_stable {I : Ideal A} (h : Jets.Stable B I) :
    Jets.Stable (chart B) (seriesIdeal I) := by
  intro a f hf
  change f ∈ seriesSpace I at hf
  change extend (B.d a) f ∈ seriesSpace I
  induction hf using Submodule.span_induction with
  | mem _ e => obtain ⟨n,x,hx,rfl⟩ := e;rw [extend_term];exact term_mem I (h a _ hx) n
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [Derivation.map_smul];exact Submodule.smul_mem _ _ h

lemma annihilator_stable {I : Ideal A} (h : Jets.Stable B I) : Jets.Stable B (annihilator I) := by
  intro i x hx y hy
  have e := congrArg (B.d i) (hx y hy)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx _ (h i y hy),zero_add,map_zero] at e
  exact (mul_comm _ _).trans e

end HaefligerThurston.WeightedJets
