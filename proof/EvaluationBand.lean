import EvaluationPack
/-!
# Exact representatives of nonnegative polynomial bands
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Poly
open Sharp WeightedCE WeightedCE.Grading Polynomial
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  {D : Chart ι A} {S : Submodule ℚ (ι → A)}
  (s : Region D S) {a N : ℕ} {x y : Laurent s}

abbrev Band (a N : ℕ) := (Laurent.grading s).Slice a N (Int.natCast_nonneg a)

def polynomial (a N : ℕ) : Band s a N →ₗ[ℚ] (ι → A[X]) :=
  (pack s).comp Slice.incl

lemma masked (hx : x ∈ (Laurent.grading s).lower a) (N : ℕ) :
    Close (X : A[X]) N (pack s ((Laurent.grading s).mask N x)) (pack s x) := by
  intro i
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [coeff_sub, pack_coeff s (Int.natCast_nonneg a) (mask_lower _ hx),
    pack_coeff s (Int.natCast_nonneg a) hx, index_mask, ite_eq_left (by omega), sub_self]

lemma polynomial_low (v : Band s a N) (i : ι) : X^a ∣ polynomial s a N v i := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [polynomial, LinearMap.comp_apply, pack_coeff s (Int.natCast_nonneg a) (Slice.lower_incl v),
    index_low s (Slice.lower_incl v) (by omega)]
  rfl

lemma polynomial_bracket (v w : Band s a N) : Close (X : A[X]) N (polynomial s a N ⁅v,w⁆)
    (vfBracket (poly D) (polynomial s a N v) (polynomial s a N w)) := by
  rw [polynomial,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply, Slice.incl_lie,
    ← pack_lie s (Int.natCast_nonneg a) (Slice.lower_incl v) (Slice.lower_incl w)]
  exact masked s (lower_closes (Int.natCast_nonneg a) _ (Slice.lower_incl v) _ (Slice.lower_incl w)) N

lemma polynomial_injective {v w : Band s a N}
    (h : Close (X : A[X]) N (polynomial s a N v) (polynomial s a N w)) : v = w := by
  apply Slice.incl_injective
  apply index_ext
  intro j
  by_cases hj : j < (a:ℤ)
  · rw [index_low s (Slice.lower_incl v) hj, index_low s (Slice.lower_incl w) hj]
  by_cases hk : j < (N:ℤ)
  · have e : (j.toNat:ℤ)= j := by omega
    apply Subtype.ext;funext i
    have q := X_pow_dvd_iff.mp (h i) j.toNat (by omega)
    rw [coeff_sub,sub_eq_zero,polynomial,LinearMap.comp_apply,LinearMap.comp_apply,
      pack_coeff s (Int.natCast_nonneg a) (Slice.lower_incl v),
      pack_coeff s (Int.natCast_nonneg a) (Slice.lower_incl w), e] at q
    exact q
  rw [← Slice.fixed v, ← Slice.fixed w, index_mask, index_mask, ite_eq_right hk, ite_eq_right hk]

lemma realize (a N : ℕ) (F : ι → A[X])
    (mem : ∀ k, (fun i => (F i).coeff k) ∈ S) (low : ∀ i, X^a ∣ F i) :
    ∃ v : Band s a N, Close (X : A[X]) N (polynomial s a N v) F := by
  let u : ℕ → S := fun k => ⟨_,mem k⟩
  let x := ∑ k ∈ Finset.range N, Laurent.pure s k (u k)
  have hx : x ∈ (Laurent.grading s).lower a := by
    apply Submodule.sum_mem
    intro k _
    by_cases h : a ≤ k
    · exact pure_lower (Int.ofNat_le.mpr h) (show _ ∈ (Laurent.grading s).G k from ⟨u k,rfl⟩)
    have hu : u k = 0 := by
      apply Subtype.ext; funext i
      exact X_pow_dvd_iff.mp (low i) k (by omega)
    rw [hu,map_zero]
    exact Submodule.zero_mem _
  let v : Band s a N := ⟨_,Submodule.mem_map.mpr ⟨x,hx,rfl⟩⟩
  refine ⟨v,fun i => (masked s hx N i).trans ?_⟩
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [coeff_sub,pack_coeff s (Int.natCast_nonneg a) hx]
  have e : index s k x = u k := by
    unfold x
    rw [map_sum]
    simp [index_pure,Finset.mem_range,hk]
  rw [e]; exact sub_self _

end HaefligerThurston.Evaluation.Poly
