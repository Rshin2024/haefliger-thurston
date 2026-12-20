import FiniteCritical.ReproduceNorm

/-!
# Signed smoothing with exact polynomial reproduction

One family of compactly supported smooth convolution kernels suffices at
all scales. The operator of order r reproduces every smooth field with
zero derivative in order r+1. Its local L¹ bound controls every requested
derivative by the average over the open sampling ball.
-/

noncomputable section
namespace Critical.Reproduce

open MeasureTheory Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Existence with a constant independent of scale, center and input. -/
def kernel [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (r : ℕ) :
    Kernel μ r where
  S := op μ r
  C := (estimate_range μ r r).choose
  one_le := (estimate_range μ r r).choose_spec.1
  smooth hs hf := smooth μ r hs hf
  add _ hf hg := add μ r _ hf hg
  smul _ _ c := smul μ r _ _ c
  sub _ hf hg := sub μ r _ hf hg
  local_eq hs hf hg := local_value μ r hs hf hg
  reproduce _ hf hz := reproduce μ r _ hf hz
  estimate := (estimate_range μ r r).choose_spec.2

variable {μ : Measure E} {r : ℕ} (K : Kernel μ r) {s : ℝ} {f P : E → E}

omit [BorelSpace E] in
theorem Kernel.pos : 0 < K.C := zero_lt_one.trans_le K.one_le

/-- The same operator bundled as a linear map on continuous fields. -/
def Kernel.linear (hs : 0 < s) : C(E,E) →ₗ[ℝ] C(E,E) where
  toFun f := ⟨K.S s f,(K.smooth hs f.continuous).continuous⟩
  map_add' f g := ContinuousMap.ext (congrFun (K.add hs f.continuous g.continuous))
  map_smul' c f := ContinuousMap.ext (congrFun (K.smul hs f.continuous c))

omit [BorelSpace E] in
theorem Kernel.subtract (hs : 0 < s) (hf : Continuous f)
    (hp : ContDiff ℝ ∞ P) (hz : ∀ z, iteratedFDeriv ℝ (r+1) P z = 0) :
    K.S s (f-P) = K.S s f - P := by
  rw [K.sub hs hf hp.continuous,K.reproduce hs hp hz]

omit [BorelSpace E] in
/-- Subtract the same polynomial at every active scale before differentiating. -/
theorem Kernel.remainder {k : ℕ} (hs : 0 < s) (hf : Continuous f)
    (hp : ContDiff ℝ ∞ P) (hz : ∀ z, iteratedFDeriv ℝ (r+1) P z = 0)
    (hk : k ≤ r) (x : E) :
    ‖iteratedFDeriv ℝ k (K.S s f - P) x‖ ≤
      K.C * (s^k)⁻¹ / μ.real (ball x s) * ∫ y in ball x s, ‖f y - P y‖ ∂μ := by
  rw [← K.subtract hs hf hp hz]
  exact K.estimate hs (hf.sub hp.continuous) hk x

end Critical.Reproduce
