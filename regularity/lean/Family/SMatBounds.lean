import Family.SMatInterface
import FiniteCritical.CalculusJacobian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Uniform bounds on the determinant and the dual tensor on the sphere. -/

noncomputable section
namespace HTFamily
open Metric

private theorem sphere_compact_bound {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set X} (hK : IsCompact K) (f : X → Y)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ K, ‖f x‖ ≤ L ∧
      ∀ y ∈ K, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  have hloc : LocallyLipschitzOn K f := by
    intro x hx
    obtain ⟨c, s, hs, h⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨c, s, mem_nhdsWithin_of_mem_nhds hs, h⟩
  obtain ⟨c, hc⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hloc.continuousOn
  refine ⟨max (max 1 b) (c : ℝ), (le_max_left ..).trans (le_max_left ..), fun x hx => ?_⟩
  refine ⟨(hb x hx).trans ((le_max_right ..).trans (le_max_left ..)), fun y hy => ?_⟩
  have h := hc.dist_le_mul x hx y hy
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

private theorem sphere_contDiff_trans (d : ℕ) :
    ContDiff ℝ 1 (fun p : Matrix d × E d => trans p.1 p.2) := by
  apply contDiff_euclidean.mpr
  intro i
  change ContDiff ℝ 1 (fun p : Matrix d × E d => inner ℝ p.2 (p.1 (basis i)))
  exact contDiff_snd.inner ℝ (contDiff_fst.clm_apply contDiff_const)

private theorem sphere_contDiff_power (d : ℕ) :
    ContDiff ℝ 1 (power (d := d)) := by
  apply contDiff_pi.mpr
  intro a
  change ContDiff ℝ 1 (fun v : E d => ∏ j, v (a j))
  apply contDiff_prod
  intro j _
  exact contDiff_euclidean.mp (contDiff_id (𝕜 := ℝ) (n := 1) (E := E d)) (a j)

private def sphere_pair {d : ℕ} (p : Matrix d × E d) : E d × Tensor d :=
  (dual (trans p.1 p.2), power (dual (trans p.1 p.2)))

private theorem sphere_pair_diff {d : ℕ} (p : Matrix d × E d) (h : trans p.1 p.2 ≠ 0) :
    ContDiffAt ℝ 1 sphere_pair p := by
  have ht := (sphere_contDiff_trans d).contDiffAt (x := p)
  have hu : ContDiffAt ℝ 1 (fun q : Matrix d × E d => dual (trans q.1 q.2)) p :=
    ((ht.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))).smul ht
  exact hu.prodMk ((sphere_contDiff_power d).contDiffAt.comp p hu)

/-- Bound all sphere observations on a compact set avoiding the zero covector. -/
theorem sphere_bounds (d : ℕ) [NeZero d] {C : ℝ} (hC : 1 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ SphereBounds d C L := by
  let := FiniteDimensional.proper ℝ (Matrix d)
  obtain ⟨D, hD, hd⟩ := sphere_compact_bound
    (isCompact_closedBall (0 : Matrix d) (C + 1)) (fun A => A.det)
    (fun _ _ => (Critical.Calculus.det_smooth (E d)).contDiffAt)
  let K := closedBall (0 : Matrix d × E d) (C + 1) ∩
    {p : Matrix d × E d | 1 ≤ (C + 1) * ‖trans p.1 p.2‖}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (continuous_const.mul
        (sphere_contDiff_trans d).continuous.norm))
  have hn (p : Matrix d × E d) (hp : p ∈ K) : trans p.1 p.2 ≠ 0 := by
    intro h
    have hl : 1 ≤ (C + 1) * ‖trans p.1 p.2‖ := hp.2
    rw [h, norm_zero, mul_zero] at hl
    exact (not_le.mpr zero_lt_one) hl
  obtain ⟨R, hR, hr⟩ := sphere_compact_bound hK sphere_pair
    (fun p hp => sphere_pair_diff p (hn p hp))
  have mA {A : Matrix d} (hA : MatOK C A) : A ∈ closedBall (0 : Matrix d) (C+1) := by
    simpa only [mem_closedBall, dist_zero_right] using hA.upper
  have mp {A : Matrix d} (hA : MatOK C A) {θ : E d} (hθ : ‖θ‖ = 1) : (A, θ) ∈ K := by
    refine ⟨?_, hθ ▸ hA.lower θ⟩
    rw [mem_closedBall, dist_zero_right, Prod.norm_mk]
    exact max_le hA.upper (hθ.le.trans (hC.trans (le_add_of_nonneg_right zero_le_one)))
  refine ⟨max D R, hD.trans (le_max_left ..), ?_⟩
  intro A B hA hB θ ψ hθ hψ
  obtain ⟨hdv, hdl⟩ := hd A (mA hA)
  have hdif := hdl B (mA hB)
  rw [Real.norm_eq_abs] at hdv hdif
  obtain ⟨hv, hl⟩ := hr (A, θ) (mp hA hθ)
  obtain ⟨hu, hw⟩ := norm_prod_le_iff.mp (hv.trans (le_max_right D R))
  have hsize : ‖(A, θ) - (B, ψ)‖ ≤ ‖A - B‖ + ‖θ - ψ‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hdist := (hl (B, ψ) (mp hB hψ)).trans (mul_le_mul (le_max_right D R) hsize
    (norm_nonneg _) (zero_le_one.trans (hR.trans (le_max_right ..))))
  obtain ⟨hud, hwd⟩ := norm_prod_le_iff.mp hdist
  exact ⟨(le_abs_self _).trans (hdv.trans (le_max_left ..)),
    hdif.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)), hu, hud, hw, hwd⟩

end HTFamily
