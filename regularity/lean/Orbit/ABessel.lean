import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Metrizable.Urysohn

/-! # Finite Bessel bound from continuous test functions -/
noncomputable section
namespace HTOrbit
open MeasureTheory Filter
open scoped Topology

private theorem bessel_inner {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    {u v : Lp ℝ 2 μ} {f g : Y → ℝ}
    (hu : u =ᵐ[μ] f) (hv : v =ᵐ[μ] g) :
    inner ℝ u v = ∫ y, f y * g y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with y hy hz
  rw [Real.inner_apply, hy, hz]

/-- Approximate all the tested coefficients along one sequence index.
The estimate only involves the prescribed finite set of coefficients. -/
theorem A_bessel {G Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {B : ℝ} (hb : 0 ≤ B)
    (V : G → Y → ℝ) (hv : ∀ a, MemLp (V a) 2 μ) (S : Finset G)
    (h : ∀ W : G → C(Y, ℝ), (∑ a ∈ S, ∫ y, V a y * W a y ∂μ)^2 ≤
      B * (∑ a ∈ S, ∫ y, (W a y)^2 ∂μ)) :
    (∑ a ∈ S, ∫ y, (V a y)^2 ∂μ) ≤ B := by
  let u : G → Lp ℝ 2 μ := fun a => (hv a).toLp (V a)
  let e : C(Y, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  have hd : DenseRange e := ContinuousMap.toLp_denseRange ℝ μ ℝ (by simp)
  have approx (a : G) : ∃ w : ℕ → C(Y, ℝ), Tendsto (fun k => e (w k)) atTop (𝓝 (u a)) := by
    obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.mp (hd (u a))
    choose w hw using hf
    exact ⟨w, hlim.congr (fun k => (hw k).symm)⟩
  choose W hW using approx
  have he (w : C(Y, ℝ)) : e w =ᵐ[μ] w := ContinuousMap.coeFn_toLp μ w
  have hu (a : G) : u a =ᵐ[μ] V a := (hv a).coeFn_toLp
  have htest (k : ℕ) :
      (∑ a ∈ S, inner ℝ (u a) (e (W a k))) ^ 2 ≤
        B * ∑ a ∈ S, inner ℝ (e (W a k)) (e (W a k)) := by
    simpa only [bessel_inner (hu _) (he _), bessel_inner (he _) (he _), sq] using
      (show (∑ a ∈ S, ∫ y, V a y * W a k y ∂μ)^2 ≤
        B * ∑ a ∈ S, ∫ y, (W a k y)^2 ∂μ from h (fun a => W a k))
  have hleft := tendsto_finsetSum S (f := fun a k => inner ℝ (u a) (e (W a k)))
    (fun a _ => Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u a)) (hW a))
  have hright := tendsto_finsetSum S (f := fun a k => inner ℝ (e (W a k)) (e (W a k)))
    (fun a _ => Filter.Tendsto.inner (𝕜 := ℝ) (hW a) (hW a))
  have hle := le_of_tendsto_of_tendsto' (hleft.pow 2) (hright.const_mul B) htest
  have hi (a : G) : inner ℝ (u a) (u a) = ∫ y, (V a y)^2 ∂μ := by
    rw [bessel_inner (hu a) (hu a)]
    simp only [sq]
  simp only [hi] at hle
  rw [sq] at hle
  by_contra! hgt
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_right hgt (hb.trans_lt hgt))

end HTOrbit
