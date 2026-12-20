import Pair.WSeq
import Pair.WTarget
import Orbit.WDyad
import Pair.PFormLaws
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A common integration ball and a vanishing bound for the Gram error -/
noncomputable section
namespace HTPair
open MeasureTheory Metric Filter
open scoped Topology

variable {d : Shape} {n : ℕ} {x : E d} {r δ β a L : ℝ}

theorem uniformD.close_enough {g h : Maps d} (hg : uniformD g) (hh : uniformD h)
    {C : ℕ → ℝ} (hC : Tendsto C atTop atTop) :
    ∀ᶠ m in atTop, ∀ y : E d, dist (g m y) (h m y) ≤ C m := by
  obtain ⟨A, _, ha⟩ := hg
  obtain ⟨B, _, hb⟩ := hh
  filter_upwards [hC.eventually (eventually_ge_atTop (A+B))] with m hm y
  apply (dist_triangle _ y _).trans
  rw [dist_comm y (h m y),dist_eq_norm,dist_eq_norm]
  exact (add_le_add ((ha m).1.size y).value ((hb m).1.size y).value).trans hm

theorem GridData.mean_away {G : Grid d n} (hG : GridData x r β a L G)
    {Ω : Type} [Fintype Ω] (u : Fin n → Ω → Tone d)
    (i j : Fin d.p) (g h : D d) (W V : Mask d)
    (y : E d) (hy : g y ∉ closedBall x r) :
    G.meanGram u i j g h W V y - G.pointTarget i j g h W V y = 0 := by
  have hz (q : Cell d n) : G.bump q (g y) = 0 := by
    by_contra hn
    exact hy (hG.loc q (subset_tsupport _ hn))
  simp [Grid.meanGram, Grid.pointTarget, Grid.pulse, hG.total_out (g y) hy, hz, HTPair.W.avg_zero]


lemma Form.product_lip {G : Grid d n} {C C' : ℝ} {J J' : ℕ} {W V : Mask d}
    (hW : Form G C J W) (hV : Form G C' J' V)
    (k : ℕ) (y : E d) (q q' : Freq d) :
    |W k y q * V k y q - W k y q' * V k y q'| ≤
       2 * (|C| * |C'|) * dist q q' := by
  have h1 := (hW.bound k y q).trans (le_abs_self _)
  have h2 := (hV.bound k y q').trans (le_abs_self _)
  have h3 := (hW.lip_q k y q q').trans (mul_le_mul_of_nonneg_right
    (le_abs_self _) dist_nonneg)
  have h4 := (hV.lip_q k y q q').trans (mul_le_mul_of_nonneg_right
    (le_abs_self _) dist_nonneg)
  have he : W k y q * V k y q - W k y q' * V k y q' =
      W k y q * (V k y q - V k y q') + (W k y q - W k y q') * V k y q' := by ring
  rw [he]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul h1 h4 (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul h3 h2 (abs_nonneg _) (mul_nonneg (abs_nonneg _) dist_nonneg))).trans_eq ?_
  ring

namespace WSeq
variable (S : WSeq x r δ β a L)

lemma gram_rate (K K' : ℝ) :
    Tendsto (fun m => a^2 * (S.η m + |K| * |K'| *
      (L * (((S.N m:ℝ)+1)/(wh (S.N m))^2)))) atTop (𝓝 0) := by
  have hw : Tendsto (fun n : ℕ => ((n:ℝ)+1) / (wh n)^2) atTop (𝓝 0) :=
    HTOrbit.tendsto_succ_div_wh_sq
  have ht := (S.hη.add (((hw.comp S.hN).const_mul L).const_mul (|K| * |K'|))).const_mul
    (a^2)
  simpa only [Function.comp_def, mul_zero, add_zero] using ht

end WSeq
end HTPair
