import Gap.WCore

/-! # Passing between real-coordinate products and Euclidean L² -/
noncomputable section
namespace Gap.W
open MeasureTheory Critical.Spectral

variable {n : ℕ}

def coords (n : ℕ) : X n ≃ₜ E n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toHomeomorph

def witness {f : X n → ℝ} (hf : MemLp f 2 volume) : Hn n :=
  (hf.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin n))).toLp _

lemma witness_ae {f : X n → ℝ} (hf : MemLp f 2 volume) :
    (witness hf : E n → ℝ) =ᵐ[volume] f ∘ WithLp.ofLp :=
  (hf.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin n))).coeFn_toLp

lemma integral_coordinates (f : X n → ℝ) :
    (∫ x : E n, f (WithLp.ofLp x)) = ∫ x, f x :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp' f

lemma inner_witness {u : X n → ℝ} (hu : MemLp u 2 volume)
    (z : Hn n) (f : E n → ℝ) (hz : (z : E n → ℝ) =ᵐ[volume] f) :
    inner ℝ z (witness hu) = ∫ y, u y * f (coords n y) := by
  rw [L2.inner_def, ← integral_coordinates]
  apply integral_congr_ae
  filter_upwards [witness_ae hu,hz] with x h1 h2
  rw [Real.inner_apply,h1,h2]
  exact mul_comm _ _

lemma norm_coordinates (z : Hn n) (f : E n → ℝ) (hz : (z : E n → ℝ) =ᵐ[volume] f) :
    ‖z‖^2 = ∫ y, (f (coords n y))^2 := by
  rw [l2_norm_square, ← integral_coordinates]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  exact congrArg (· ^ 2) hx

lemma norm_bound_coordinates (z : Hn n) {f : X n → ℝ} (hf : MemLp f 2 volume)
    (hz : ∀ᵐ x : E n, |z x| ≤ |f (WithLp.ofLp x)|) :
    ‖z‖^2 ≤ ∫ y, (f y)^2 := by
  rw [l2_norm_square, ← integral_coordinates]
  apply integral_mono_ae (Lp.memLp z).integrable_sq
    (hf.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin n))).integrable_sq
  filter_upwards [hz] with x hx
  exact sq_le_sq.mpr hx

end Gap.W
