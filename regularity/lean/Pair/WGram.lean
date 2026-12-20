import Pair.WEnvelope
import Pair.WRead
import Pair.WPick
import Pair.WPoint
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Uniform decay on a common compact support controls the integral. -/

noncomputable section
namespace HTPair
open MeasureTheory Filter Metric
open scoped Topology

private theorem integral_zero_of_ball_bound {d : Shape} (F : ℕ → E d → ℝ) (R : ℝ) (η : ℕ → ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (hb : ∀ᶠ m in atTop, ∀ x, |F m x| ≤ η m)
    (hoff : ∀ m x, x ∉ closedBall (0 : E d) R → F m x = 0) :
    Tendsto (fun m => ∫ x, F m x) atTop (𝓝 0) := by
  let B := closedBall (0 : E d) R
  have ht : Tendsto (fun m => η m * volume.real B) atTop (𝓝 0) := by
    simpa only [zero_mul] using hη.mul_const (volume.real B)
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hb] with m hm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hoff m)]
  apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
  intro x _
  rw [Real.norm_eq_abs]
  exact hm x

namespace WSeq

variable {d : Shape} {x : E d} {r δ β a L : ℝ} (S : WSeq x r δ β a L)

/-- The finite conditional mean has the same limit as the expression
using the spatial bump mark and the continuous proximity mark. -/
theorem mean_target (hL : 1 ≤ L) {g h : Maps d} (hg : uniformD g) (hh : uniformD h)
    {K K' : ℝ} {J J' : ℕ} {W V : ℕ → Mask d}
    (hW : ∀ m, Form (S.G m) K J (W m)) (hV : ∀ m, Form (S.G m) K' J' (V m))
    (i j : Fin d.p) :
    Tendsto (fun m =>
      (∫ y, (S.G m).meanGram (S.u m) i j (g m) (h m) (W m) (V m) y) -
      (S.G m).target i j (g m) (h m) (W m) (V m)) atTop (𝓝 0) := by
  obtain ⟨R, _, ho⟩ := hg.read_support x r
  let Δ := fun (m : ℕ) (y : E d) =>
    (S.G m).meanGram (S.u m) i j (g m) (h m) (W m) (V m) y -
    (S.G m).pointTarget i j (g m) (h m) (W m) (V m) y
  have ht : Tendsto (fun m => ∫ y, Δ m y) atTop (𝓝 0) := by
    apply integral_zero_of_ball_bound Δ R _ (S.gram_rate K K')
    · filter_upwards [hg.close_enough hh S.hC,
        S.hC.eventually (eventually_ge_atTop (2 * (|K| * |K'|)))] with m hm hc y
      have h₁ (k) (q) := ((hW m).bound k y q).trans (le_abs_self K)
      have h₂ (k) (q) := ((hV m).bound k y q).trans (le_abs_self K')
      have hsz : |K| * |K'| ≤ S.C m := by
        linarith only [hc,mul_nonneg (abs_nonneg K) (abs_nonneg K')]
      exact (S.data m).meanGram_point (S.law m) (S.npos m) hL (S.pos m).le
        (abs_nonneg _) (abs_nonneg _) i j (g m) (h m) (W m) (V m) y h₁ h₂ hsz
        (fun k q q' => ((hW m).product_lip (hV m) k y q q').trans
          (mul_le_mul_of_nonneg_right hc dist_nonneg)) (hm y)
    · intro m y hy
      exact (S.data m).mean_away (S.u m) i j _ _ _ _ y
        (ho m y (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hy)))
  obtain ⟨_,_,cg⟩ := hg
  obtain ⟨_,_,ch⟩ := hh
  refine ht.congr fun m => ?_
  have cw (k) (_ : k < S.N m) := (hW m).cont (S.data m) k
  have cv (k) (_ : k < S.N m) := (hV m).cont (S.data m) k
  rw [(S.data m).target_integral (cg m) (ch m) cw cv]
  exact integral_sub ((S.data m).meanGram_integrable (S.law m) (cg m) (ch m) cw cv i j)
    ((S.data m).pointTarget_integrable (cg m) (ch m) cw cv i j)

theorem gram_form (hL : 1 ≤ L) {g h : Maps d} (hg : uniformD g) (hh : uniformD h)
    {K K' : ℝ} {J J' : ℕ} {W V : ℕ → Mask d}
    (hW : ∀ m, Form (S.G m) K J (W m)) (hV : ∀ m, Form (S.G m) K' J' (V m))
    (i j : Fin d.p) :
    Tendsto (fun m =>
      (S.G m).gram (S.z m) i j (g m) (h m) (W m) (V m) -
      (S.G m).target i j (g m) (h m) (W m) (V m)) atTop (𝓝 0) := by
  have ht := (S.gram_close g h hg hh W V hW hV i j).add
    (S.mean_target hL hg hh hW hV i j)
  simpa only [sub_add_sub_cancel,add_zero] using ht

end WSeq
end HTPair
