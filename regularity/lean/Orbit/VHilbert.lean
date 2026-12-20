import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Real square-summable functions and coordinates for rectangular operators on them. -/
noncomputable section
namespace HTOrbit.V
open scoped Classical

abbrev H (ι : Type) := lp (fun _ : ι => ℝ) 2

def δ {ι : Type} (a : ι) : H ι := lp.single 2 a 1

def entry {ι κ : Type} (U : H ι →L[ℝ] H κ) (b : κ) (a : ι) : ℝ :=
  U (δ a) b

variable {ι κ μ : Type}

theorem δ_apply (a i : ι) : δ a i = if i = a then 1 else 0 := by
  by_cases h : i = a
  · subst i
    simp [δ]
  · simp [δ, h]

@[simp] theorem norm_δ (a : ι) : ‖δ a‖ = 1 := by
  rw [δ, lp.norm_single (by norm_num), norm_one]

@[simp] theorem inner_δ (v : H ι) (a : ι) : inner ℝ v (δ a) = v a := by
  rw [δ, lp.inner_single_right, Real.inner_apply, mul_one]

@[simp] theorem δ_inner (a : ι) (v : H ι) : inner ℝ (δ a) v = v a := by
  rw [δ, lp.inner_single_left, Real.inner_apply, one_mul]

theorem inner_tsum (v w : H ι) : inner ℝ v w = ∑' i, v i * w i := by
  simp only [lp.inner_eq_tsum, Real.inner_apply]

theorem inner_summable (v w : H ι) : Summable fun i => v i * w i := by
  simpa only [Real.inner_apply] using lp.summable_inner (𝕜 := ℝ) v w

theorem sq_tsum (v : H ι) : (∑' i, (v i)^2) = ‖v‖^2 := by
  simp only [sq, ← inner_tsum, real_inner_self_eq_norm_sq]

theorem sq_summable (v : H ι) : Summable fun i => (v i)^2 := by
  simpa only [sq] using inner_summable v v

theorem adj_entry (U : H ι →L[ℝ] H κ) (a : ι) (b : κ) :
    entry (ContinuousLinearMap.adjoint U) a b = entry U b a := by
  unfold entry
  rw [← inner_δ, ContinuousLinearMap.adjoint_inner_left, δ_inner]

theorem comp_entry (V : H κ →L[ℝ] H μ) (U : H ι →L[ℝ] H κ) (c : μ) (a : ι) :
    entry (V.comp U) c a = ∑' b, entry V c b * entry U b a := by
  have he := inner_tsum (ContinuousLinearMap.adjoint V (δ c)) (U (δ a))
  rw [ContinuousLinearMap.adjoint_inner_left, δ_inner] at he
  change _ = ∑' b, entry (ContinuousLinearMap.adjoint V) b c * entry U b a at he
  simp only [adj_entry] at he
  exact he

theorem comp_summable (V : H κ →L[ℝ] H μ) (U : H ι →L[ℝ] H κ) (c : μ) (a : ι) :
    Summable fun b => entry V c b * entry U b a := by
  have hs := inner_summable (ContinuousLinearMap.adjoint V (δ c)) (U (δ a))
  change Summable (fun b => entry (ContinuousLinearMap.adjoint V) b c * entry U b a) at hs
  simpa only [adj_entry] using hs

/-- Realize a vector directly from a bound on all its finite square sums. -/
def ofSq (f : ι → ℝ) {C : ℝ} (h : ∀ s : Finset ι, ∑ i ∈ s, (f i)^2 ≤ C) : H ι := by
  refine ⟨f, memℓp_gen' (C := C) ?_⟩
  intro s
  simpa [Real.rpow_two] using h s

@[simp] theorem ofSq_apply (f : ι → ℝ) {C : ℝ}
    (h : ∀ s : Finset ι, ∑ i ∈ s, (f i)^2 ≤ C) (i : ι) :
    ofSq f h i = f i := rfl

theorem norm_ofSq_sq_le (f : ι → ℝ) {C : ℝ}
    (h : ∀ s : Finset ι, ∑ i ∈ s, (f i)^2 ≤ C) : ‖ofSq f h‖^2 ≤ C := by
  rw [← sq_tsum]
  exact (sq_summable _).tsum_le_of_sum_le h

theorem norm_ofSq_le (f : ι → ℝ) {C : ℝ}
    (h : ∀ s : Finset ι, ∑ i ∈ s, (f i)^2 ≤ C) : ‖ofSq f h‖ ≤ Real.sqrt C := by
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (norm_ofSq_sq_le f h)

end HTOrbit.V
