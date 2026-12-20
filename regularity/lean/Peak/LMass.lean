import Peak.LData
import Peak.FTotal
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Positive total mass of finite masks

The pointwise lower bound concerns the mean over bands of a finite
sum of weights. Compact support comes from the common grid factor,
so there is no support assumption on the individual weights.
-/

noncomputable section
namespace Peak.Layer

open MeasureTheory Metric

variable {d : Shape} {n : ℕ}

private lemma mass_point {Λ : Type} [Fintype Λ] {G : Grid d n}
    (hn : 0 < n) (W : Λ → Weight d) (a : ℝ) (y : E d)
    (hm : (max 0 (2*G.total y - 1)) / 2 ≤
      avg (fun k : Fin n => ∑ i, W i k.val y)) :
    (a^2 / (4 * (d.p:ℝ))) * (max 0 (2*G.total y - 1) * G.total y ^ 2) * n ≤
      ∑ i, ∑ k : Fin n, a^2 * G.total y ^ 2 * W i k.val y / (2 * (d.p:ℝ)) := by
  let c := a^2 * G.total y ^ 2 / (2 * (d.p:ℝ))
  have hc : 0 ≤ c := by unfold c; positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [avg,Fintype.card_fin,le_div_iff₀ hn'] at hm
  calc
    _ = c * (max 0 (2*G.total y - 1) / 2 * n) := by unfold c; ring
    _ ≤ c * (∑ k : Fin n, ∑ i, W i k.val y) := mul_le_mul_of_nonneg_left hm hc
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold c
      ring

/-- The factor 4 consists of the normalization of the probe and the
half of the thresholded mask retained on average. -/
theorem mass_lower {Λ : Type} [Fintype Λ] {x : E d} {r δ β ε a L : ℝ}
    {G : Grid d n} (hG : GridOK x r δ β ε a L G) (hn : 0 < n)
    (W : Λ → Weight d)
    (hW : ∀ i (k : Fin n), Continuous (W i k.val))
    (hm : ∀ y, (max 0 (2*G.total y - 1)) / 2 ≤
      avg (fun k : Fin n => ∑ i, W i k.val y)) :
    a^2 * β / (4 * (d.p:ℝ)) ≤ ∑ i, G.mass (W i) := by
  let u := fun y => max 0 (2*G.total y - 1) * G.total y ^ 2
  let z := fun (i : Λ) (k : Fin n) (y : E d) =>
    a^2 * G.total y ^ 2 * W i k.val y / (2 * (d.p:ℝ))
  let c := a^2 / (4 * (d.p:ℝ))
  have ht := hG.toGridData.total_cont
  have hu : Integrable u volume := by
    have hc : Continuous u :=
      (continuous_const.max ((continuous_const.mul ht).sub continuous_const)).mul (ht.pow 2)
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall x r)
    intro y hy
    simp [u,hG.toGridData.total_out y hy]
  have hz (i : Λ) (k : Fin n) : Integrable (z i k) volume := by
    have hc : Continuous (z i k) :=
      ((continuous_const.mul (ht.pow 2)).mul (hW i k)).div_const _
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall x r)
    intro y hy
    simp [z,hG.toGridData.total_out y hy]
  have hs (i : Λ) : Integrable (fun y => ∑ k : Fin n, z i k y) volume :=
    integrable_finsetSum _ (fun k _ => hz i k)
  have hc : 0 ≤ c := by unfold c; positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hleft : c * β ≤ c * ∫ y, u y := mul_le_mul_of_nonneg_left hG.mass hc
  have he : ∑ i, G.mass (W i) = (∫ y, ∑ i, ∑ k : Fin n, z i k y) / (n:ℝ) := by
    rw [integral_finsetSum _ (f := fun i y => ∑ k : Fin n, z i k y)
      (fun i _ => hs i), Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (f := z i) (fun k _ => hz i k)]
    simp only [Grid.mass,avg,Fintype.card_fin,hG.amp,z]
  rw [he, le_div_iff₀ hn']
  calc
    _ = c * β * (n : ℝ) := by unfold c; ring
    _ ≤ (c * ∫ y, u y) * (n : ℝ) := mul_le_mul_of_nonneg_right hleft hn'.le
    _ = ∫ y, c * u y * (n : ℝ) := by rw [integral_mul_const,integral_const_mul]
    _ ≤ _ := integral_mono ((hu.const_mul c).mul_const _)
      (integrable_finsetSum _ (fun i _ => hs i)) (fun y => mass_point hn W a y (hm y))

end Peak.Layer
