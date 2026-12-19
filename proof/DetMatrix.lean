import DetNegative
import Mathlib.Data.Matrix.Basis

/-!
# Trace characters for matrix blocks

The Lie algebra has the direct decomposition into its traceless part and
the scalar matrices. The trace character forced on a traceless invariant
is the scalar central weight divided by the dimension. Transpose
compatibility gives the sign change on the dual block.

We also transfer the mixed tensor obstruction through an equivariant
embedding, accounting for the determinant twist in a static block.
-/

namespace HaefligerThurston.Determinant
open Matrix Module

variable {K d n I J : Type*} [Field K] [Fintype d] [Fintype n] [DecidableEq d]
  {c : K}

omit [Fintype n] in
/-- Transpose compatibility on the matrix units extends to every matrix. -/
theorem transpose_of_matrix_units (ρ : Matrix d d K →ₗ[K] Matrix n n K)
    (ht : ∀ i j, ρ (single j i 1) = (ρ (single i j 1))ᵀ)
    (x : Matrix d d K) : ρ xᵀ = (ρ x)ᵀ := by
  have hu (i j : d) (a : K) : ρ (single j i a) = (ρ (single i j a))ᵀ := by
    have scale (k l : d) : single k l a = a • single k l (1 : K) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [scale, scale i j, map_smul, map_smul, ht, transpose_smul]
  rw [matrix_eq_sum_single x]
  simp only [transpose_sum, transpose_single, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact hu i j _

omit [DecidableEq d] in
/-- The contragredient action is minus the transpose. Under transpose
compatibility the same column is a dual character vector of opposite weight. -/
theorem dual_trace_character (ρ : Matrix d d K → Matrix n n K)
    (ht : ∀ x, ρ xᵀ = (ρ x)ᵀ) (v : n → K)
    (h : ∀ x, ρ x *ᵥ v = (c * x.trace) • v) :
    ∀ x, (-(ρ x)ᵀ) *ᵥ v = (-c * x.trace) • v := by
  intro x
  rw [neg_mulVec, ← ht, h, trace_transpose, neg_mul, neg_smul]

theorem dual_trace_character_of_matrix_units (ρ : Matrix d d K →ₗ[K] Matrix n n K)
    (ht : ∀ i j, ρ (single j i 1) = (ρ (single i j 1))ᵀ)
    (v : n → K) (h : ∀ x, ρ x *ᵥ v = (c * x.trace) • v) :
    ∀ x, (-(ρ x)ᵀ) *ᵥ v = (-c * x.trace) • v :=
  dual_trace_character ρ (transpose_of_matrix_units ρ ht) v h

variable [CharZero K]

/-- The center fixes the normalization of a trace character on any
traceless invariant. No assumption on an irreducible decomposition is used. -/
theorem trace_character_of_traceless_invariant
    (hd : 0 < Fintype.card d) (ρ : Matrix d d K →ₗ[K] Matrix n n K)
    (v : n → K) (hsl : ∀ x : Matrix d d K, x.trace = 0 → ρ x *ᵥ v = 0)
    (hctr : ρ 1 *ᵥ v = c • v) :
    ∀ x, ρ x *ᵥ v = (c / (Fintype.card d : K) * x.trace) • v := by
  have hn : (Fintype.card d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  intro x
  have h0 : (x - (x.trace / (Fintype.card d : K)) • 1).trace = 0 := by
    rw [trace_sub, trace_smul, trace_one, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
  have he := hsl _ h0
  rw [map_sub, map_smul, sub_mulVec, smul_mulVec, hctr, sub_eq_zero, smul_smul,
    div_mul_eq_mul_div, mul_comm x.trace c, ← div_mul_eq_mul_div] at he
  exact he

variable [Fintype J] [Fintype I] [DecidableEq I]

omit [CharZero K] [Fintype J] in
/-- Transport a matrix trace character into a mixed tensor. -/
theorem embedded_trace_character
    (ρ : Matrix d d K → Matrix n n K)
    (e : (n → K) →ₗ[K] MixedTensor K (d → K) I J)
    (he : ∀ x w, lieAction I J (toLin' x) (e w) = e (ρ x *ᵥ w))
    (v : n → K) (h : ∀ x, ρ x *ᵥ v = (c * x.trace) • v) :
    ∀ T : (d → K) →ₗ[K] (d → K),
      lieAction I J T (e v) = (c * LinearMap.trace K (d → K) T) • e v := by
  intro T
  obtain ⟨x, rfl⟩ := Matrix.toLin'.surjective T
  rw [he, h, map_smul, trace_toLin'_eq]

/-- For an anchor with the det⁻¹ twist, the untwisted tensor has weight
r + 1. The identity relating the two actions displays the sign explicitly. -/
theorem anchor_no_trace_character [LinearOrder K] [IsStrictOrderedRing K]
    (hj : Fintype.card J < Fintype.card d) {r : K} (hr : 0 ≤ r)
    (ρ : Matrix d d K → Matrix n n K)
    (e : (n → K) →ₗ[K] MixedTensor K (d → K) I J)
    (hinj : Function.Injective e)
    (he : ∀ x w, lieAction I J (toLin' x) (e w) = e (ρ x *ᵥ w) + x.trace • e w)
    (v : n → K) (h : ∀ x, ρ x *ᵥ v = (r * x.trace) • v) :
    v = 0 := by
  apply hinj
  rw [map_zero]
  apply no_positive_det_lie (by rwa [finrank_pi]) (show 0 < r + 1 from add_pos_of_nonneg_of_pos hr one_pos)
  intro T
  obtain ⟨x, rfl⟩ := Matrix.toLin'.surjective T
  rw [he, h, map_smul, trace_toLin'_eq, ← add_smul, add_mul, one_mul]

/-- A homogeneous moving block satisfying both slot bounds has no action
left on the vectors killed by traceless matrices. -/
theorem moving_traceless_invariant
    (hi : Fintype.card I < Fintype.card d) (hj : Fintype.card J < Fintype.card d)
    (ρ : Matrix d d K →ₗ[K] Matrix n n K)
    (e : (n → K) →ₗ[K] MixedTensor K (d → K) I J)
    (hinj : Function.Injective e)
    (he : ∀ x w, lieAction I J (toLin' x) (e w) = e (ρ x *ᵥ w))
    (v : n → K) (hsl : ∀ x : Matrix d d K, x.trace = 0 → ρ x *ᵥ v = 0)
    (hctr : ρ 1 *ᵥ v = c • v) :
    ∀ x, ρ x *ᵥ v = 0 := by
  have hpos : 0 < Fintype.card d := Nat.zero_le _ |>.trans_lt hi
  have h := trace_character_of_traceless_invariant hpos ρ v hsl hctr
  by_cases hc : c / (Fintype.card d : K) = 0
  · intro x
    rw [h, hc, zero_mul, zero_smul]
  · have hz : e v = 0 :=
      no_nonzero_det_lie (by rwa [finrank_pi]) (by rwa [finrank_pi]) hc _ <|
        embedded_trace_character ρ e he v h
    have hv : v = 0 := hinj (hz.trans (map_zero e).symm)
    intro x
    rw [hv, mulVec_zero]

end HaefligerThurston.Determinant
