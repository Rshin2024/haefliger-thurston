import Pair.ZDefs
import Pair.ZIntegrable
import Pair.WRead
import Pair.CSignal
import Mathlib.Tactic.Ring

/-! Split the skew difference of two tensor observations into cellwise curl terms. -/

namespace HTPair
open MeasureTheory Filter

theorem z_split {d : Shape} {n : ℕ} {G : Grid d n} {z : Cell d n → Tone d}
    {x : E d} {r β amp L C D₀ : ℝ} {g b : D d} {f : Scalar d} {W : Mask d}
    (hG : GridData x r β amp L G) (hz : ∀ t, Valid n (z t))
    (hg : ctrl C g) (hb : ctrl D₀ b)
    (hW : ∀ k, k < n → Continuous (Function.uncurry (W k)))
    (i : Fin d.p) (l : Ind d) (p : Fin d.d) (j : I d)
    (hf : ∀ x k, fderiv ℝ f x (basis k) = form g x (Function.update l p k)) :
    zObs G z i g b W l j - zObs G z i g b W (Function.update l p j) (l p) =
      amp * ∫ y, ∑ q, zTerm f b (z q) i (fun t => W (z q).band t (z q).q)
        (fun t => G.bump q (b t)) (l p) j y := by
  unfold zObs
  rw [← integral_sub (z_integrable hG hz hg hb hW i l j)
    (z_integrable hG hz hg hb hW i (Function.update l p j) (l p)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Grid.read, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  simp only [zTerm, zScale, hf, Function.update_eq_self, hG.amp]
  ring

end HTPair
