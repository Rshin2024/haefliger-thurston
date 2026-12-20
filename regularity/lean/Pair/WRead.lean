import Pair.FTotal
import Pair.WObs

/-! # Uniform estimates for readings on all active bands -/
noncomputable section
namespace HTPair
open Metric

variable {d : Shape} {n : ℕ} {x : E d} {r β a L : ℝ} {G : Grid d n}

theorem uniformD.read_support {g : Maps d} (hg : uniformD g) (x : E d) (r : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ m y, R < ‖y‖ → g m y ∉ closedBall x r := by
  obtain ⟨C,hC,h⟩ := hg
  refine ⟨max C (r+‖x‖), (zero_lt_one.trans_le hC).trans_le (le_max_left ..),?_⟩
  intro m y hy hmem
  have hfix : g m y = y := (h m).1.supp y
    (mt mem_closedBall_zero_iff.mp ((le_max_left _ _).trans_lt hy).not_ge)
  rw [hfix,mem_closedBall,dist_eq_norm] at hmem
  exact hy.not_ge (((norm_le_norm_sub_add y x).trans
    (add_le_add_left hmem _)).trans (le_max_right ..))

namespace GridData
variable (hG : GridData x r β a L G)
include hG

theorem read_out (z : Cell d n → Tone d) (i : Fin d.p) (g : D d)
    (W : Mask d) (y : E d) (hy : g y ∉ closedBall x r) :
    G.read z i g W y = 0 := by
  have hz (q : Cell d n) : G.bump q (g y) = 0 := by
    by_contra hn
    exact hy (hG.loc q (subset_tsupport _ hn))
  simp [Grid.read,hz]

theorem read_bound {z : Cell d n → Tone d} (hz : ∀ q, Valid n (z q))
    (i : Fin d.p) (g : D d) {W : Mask d} (y : E d) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ k, k < n → ∀ ξ, |W k y ξ| ≤ B) : |G.read z i g W y| ≤ |a| * B := by
  unfold Grid.read
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [hG.amp]
  calc
    _ ≤ ∑ q, |a| * G.bump q (g y) * B := by
      apply Finset.sum_le_sum
      intro q _
      have hev : |(z q).eval i (g y)| ≤ 1 := by
        unfold Tone.eval
        split
        · exact Real.abs_cos_le_one _
        · simp
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hG.nonneg q _)]
      exact mul_le_mul (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _)
        (hG.nonneg _ _)) hev) (hw _ (hz q).idx (z q).q) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (hG.nonneg _ _))
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (hG.total_le _)) hB

theorem read_sub {z : Cell d n → Tone d} (hz : ∀ q, Valid n (z q))
    (i : Fin d.p) (g : D d) {W V : Mask d} (y : E d) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ k, k < n → ∀ ξ, |W k y ξ - V k y ξ| ≤ B) :
    |G.read z i g W y - G.read z i g V y| ≤ |a| * B := by
  simpa only [Grid.read, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] using
    hG.read_bound hz i g (W := W-V) y hB hw

end GridData
end HTPair
