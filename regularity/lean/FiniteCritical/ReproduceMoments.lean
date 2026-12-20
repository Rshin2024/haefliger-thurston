import FiniteCritical.ReproduceBase
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

/-!
# Reproduction by a recursive two-scale extrapolation

If an operator already reproduces degree n, combining its values at
s/2 and s cancels degree n+1. The proof uses constancy of the highest
derivative instead of a basis of homogeneous polynomials.
-/

noncomputable section
namespace Critical.Reproduce

open MeasureTheory Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ratio (n : ℕ) : ℝ := (1/2 : ℝ)^(n+1)

theorem ratio_pos (n : ℕ) : 0 < ratio n := by unfold ratio; positivity

theorem ratio_lt (n : ℕ) : ratio n < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)

def center (x : E) (f : E → E) : E → E := fun y => f (x + (1/2 : ℝ) • (y-x))

theorem center_smooth {f : E → E} (x : E) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (center x f) :=
  hf.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _))

theorem center_jet {f : E → E} (x y : E) (k : ℕ) (hf : ContDiff ℝ ∞ f) :
    iteratedFDeriv ℝ k (center x f) y =
      (1/2 : ℝ)^k • iteratedFDeriv ℝ k f (x + (1/2 : ℝ) • (y-x)) := by
  let w := fun z : E => f (x + z)
  have hw : ContDiff ℝ k w := (hf.of_le (by simp)).comp (contDiff_const.add contDiff_id)
  rw [show center x f = (fun t => w ((1/2 : ℝ) • (t-x))) from rfl]
  rw [iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun z => w ((1/2 : ℝ) • z)) k x y,
    iteratedFDeriv_comp_const_smul _ hw]
  unfold w
  simp only [iteratedFDeriv_comp_add_left]

theorem top_constant {f : E → E} {k : ℕ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ y, iteratedFDeriv ℝ (k+1) f y = 0) (x y : E) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k f y := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
    hf.differentiable_iteratedFDeriv (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
  refine is_const_of_fderiv_eq_zero hd ?_ x y
  intro z
  exact norm_eq_zero.mp (by rw [norm_fderiv_iteratedFDeriv,hz,norm_zero])

theorem drop_degree {f : E → E} {n : ℕ} (x : E) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ y, iteratedFDeriv ℝ (n+1+1) f y = 0) (y : E) :
    iteratedFDeriv ℝ (n+1) (center x f - ratio n • f) y = 0 := by
  have hc : ContDiff ℝ (n+1 : ℕ) (center x f) := (center_smooth x hf).of_le (by simp)
  have hf' : ContDiff ℝ (n+1 : ℕ) f := hf.of_le (by simp)
  have hs : ContDiff ℝ (n+1 : ℕ) (ratio n • f) := hf'.const_smul _
  rw [iteratedFDeriv_sub hc hs, Pi.sub_apply, iteratedFDeriv_const_smul_apply hf'.contDiffAt,
    center_jet _ _ _ hf, top_constant hf hz _ y, ratio, sub_self]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : ℝ} {f g : E → E}

/-- An order n smoothing operator. It is a linear combination of n+1
dilates of the same compact bump, at scales s, s/2, ..., s/2^n. -/
def op : ℕ → ℝ → (E → E) → E → E
  | 0, s, f => base μ s f
  | n+1, s, f => (1 - ratio n)⁻¹ • (op n (s/2) f - ratio n • op n s f)

theorem smooth (n : ℕ) (hs : 0 < s) (hf : Continuous f) :
    ContDiff ℝ ∞ (op μ n s f) := by
  induction n generalizing s with
  | zero => exact base_smooth μ hs hf
  | succ n ih =>
    rw [op]
    exact ((ih (by positivity : 0 < s/2)).sub ((ih hs).const_smul _)).const_smul _

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem centered (n : ℕ) (s : ℝ) (f : E → E) (x : E) :
    op μ n s (center x f) x = op μ n (s/2) f x := by
  induction n generalizing s with
  | zero =>
    rw [op,op,base,base]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => by
      simp only [center,show x + (1/2 : ℝ) • (x - s • z - x) = x - (s/2) • z by module])
  | succ n ih =>
    rw [op,op]
    simp only [Pi.smul_apply, Pi.sub_apply, ih]

theorem add (n : ℕ) (s : ℝ) (hf : Continuous f) (hg : Continuous g) :
    op μ n s (f+g) = op μ n s f + op μ n s g := by
  induction n generalizing s with
  | zero =>
    funext x
    simp only [op, base, Pi.add_apply, smul_add]
    exact integral_add (base_integrable μ s hf x) (base_integrable μ s hg x)
  | succ n ih =>
    rw [op, ih, ih, op, op]
    module

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem smul (n : ℕ) (s : ℝ) (f : E → E) (c : ℝ) :
    op μ n s (c • f) = c • op μ n s f := by
  induction n generalizing s with
  | zero =>
    funext x
    simp only [op,base,Pi.smul_apply]
    rw [← integral_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun _ => smul_comm ..))
  | succ n ih =>
    rw [op, ih, ih, op]
    module

theorem sub (n : ℕ) (s : ℝ) (hf : Continuous f) (hg : Continuous g) :
    op μ n s (f-g) = op μ n s f - op μ n s g := by
  rw [sub_eq_add_neg, add μ n s hf hg.neg, sub_eq_add_neg]
  simpa only [neg_one_smul] using congrArg (fun h => op μ n s f + h) (smul μ n s g (-1))

/-- Exact reproduction in the differential criterion for polynomial degree.
The input need not be bounded or compactly supported. -/
theorem reproduce (n : ℕ) (s : ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ y, iteratedFDeriv ℝ (n+1) f y = 0) : op μ n s f = f := by
  induction n generalizing f with
  | zero =>
    have hc : ∀ x y, f x = f y := is_const_of_fderiv_eq_zero
      (hf.differentiable (by simp)) (fun x => norm_eq_zero.mp (by
        rw [← norm_iteratedFDeriv_one,hz x,norm_zero]))
    funext x
    rw [op,base]
    refine Eq.trans ?_ ((unitBump E).integral_normed_smul μ (f x))
    exact integral_congr_ae (Filter.Eventually.of_forall
      (fun z => congrArg ((unitBump E).normed μ z • ·) (hc _ x)))
  | succ n ih =>
    funext x
    have hh := center_smooth x hf
    have hs : ContDiff ℝ ∞ (ratio n • f) := hf.const_smul _
    have hm := congrFun (ih (f := center x f - ratio n • f) (hh.sub hs)
      (drop_degree x hf hz)) x
    rw [sub μ n s hh.continuous hs.continuous, smul, Pi.sub_apply,
      centered, Pi.smul_apply] at hm
    rw [op,Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,hm,Pi.sub_apply,Pi.smul_apply]
    have hn := (sub_pos.mpr (ratio_lt n)).ne'
    have he : center x f x = f x := by simp [center]
    rw [he, show f x - ratio n • f x = (1 - ratio n) • f x by rw [sub_smul,one_smul],
      inv_smul_smul₀ hn]

end Critical.Reproduce
