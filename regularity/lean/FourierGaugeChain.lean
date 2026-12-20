import FourierTraceEdges
import RapidDifference
import DiagramControl
import DiagramTorus
/-!
# Pointwise bounds through a smooth changing variable
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid
open scoped Topology ContDiff NNReal

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n m k r j : ℕ} {a b c d C : ℝ} {f : E → F} {x y : E → E}

def price (n : ℕ) (a b : ℝ) := (n.factorial:ℝ)*a*b^n

def variation (a b : ℝ) : ℕ→ℝ
  | 0 => a
  | n+1 => variation a b n + 2^n*(variation a b n*b + price n a b)

lemma price_nn (ha : 0≤a) (hb : 0≤b) (n : ℕ) : 0 ≤ price n a b := by
  unfold price;positivity

lemma variation_le (ha : 0≤a) (hb : 0≤b) (n : ℕ) : a ≤ variation a b n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h := ha.trans ih
    have hp := price_nn ha hb n
    rw [variation]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

lemma compose (hf : ContDiff ℝ ∞ f) (hx : ContDiff ℝ ∞ x)
    (hb : 1≤b) (v : Size f n a) (w : Size (fderiv ℝ x) n b) :
    Size (f ∘ x) n (price n a b) := by
  intro z i hi
  have ha := (v 0).nonneg
  have he (j : ℕ) (hj : 1≤j) (e : j ≤ i) :
      ‖iteratedFDeriv ℝ j x z‖ ≤ b^j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [←norm_iteratedFDeriv_fderiv]
    exact (w z _ (by omega)).trans (le_self_pow₀ hb (by omega))
  apply (norm_iteratedFDeriv_comp_le (n:=i) hf hx (by simp) z
    ((v _).mono hi le_rfl) he).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hi)) ha)
    (pow_le_pow_right₀ hb hi) (by positivity) (by positivity)

lemma difference_def (hf : ContDiff ℝ ∞ f) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    fderiv ℝ (f ∘ x - f ∘ y) =
    (fun z => ContinuousLinearMap.compL ℝ E E F
      ((fderiv ℝ f ∘ x - fderiv ℝ f ∘ y) z) (fderiv ℝ x z)) +
    (fun z => ContinuousLinearMap.compL ℝ E E F
      ((fderiv ℝ f ∘ y) z) (fderiv ℝ (x-y) z)) := by
  funext z
  have hv := hx.differentiable (by simp) z
  have hw := hy.differentiable (by simp) z
  have hu := hf.differentiable (by simp)
  rw [fderiv_sub ((hu _).comp z hv) ((hu _).comp z hw),fderiv_comp _ (hu _) hv,
    fderiv_comp _ (hu _) hw]
  simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,fderiv_sub hv hw,
    ContinuousLinearMap.compL_apply,ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,
    sub_add_sub_cancel]

lemma bilinear {f : E → E →L[ℝ] F} {g : E → E →L[ℝ] E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Size f n a) (k : Size g n b) :
    Size (fun z => ContinuousLinearMap.compL ℝ E E F (f z) (g z)) n (2^n*a*b) := by
  intro z i hi
  have e : (∑ l ∈ Finset.range (i+1), (i.choose l:ℝ)) = 2^i :=
    by exact_mod_cast Nat.sum_range_choose i
  apply (Rapid.bilinear hf hg ((h z).mono hi le_rfl) ((k z).mono hi le_rfl)).trans
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hi) (h 0).nonneg) (k 0).nonneg

lemma value (hf : ContDiff ℝ ∞ f) (v : Size f (n+1) a) (e : Size (x-y) n c) (z : E) :
    ‖(f ∘ x - f ∘ y) z‖ ≤ a*c := by
  let A : ℝ≥0 := ⟨a,(v 0).nonneg⟩
  have h : LipschitzWith A f := lipschitzWith_of_nnnorm_fderiv_le
    (hf.differentiable (by simp)) (fun z => ((v z).next).value)
  exact (h.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (e z).value (v 0).nonneg)

end HaefligerThurston.Fourier.Gauge
