import Pair.ZDefs
import Pair.CEntry
import Pair.CSignal
import Pair.WIntegrals

/-! Compactly supported skew tests and their uniform frequency factors. -/
noncomputable section
namespace HTPair
open MeasureTheory

variable {d : Shape} {n : ℕ} {x : E d} {r β amp L C D₀ : ℝ}
  {G : Grid d n} {z : Cell d n → Tone d} {g b : D d} {W : Mask d}

theorem z_trans_bound (hb : ctrl D₀ b) (y : E d) (q : Freq d) (j : I d) :
    |trans (fderiv ℝ (b : E d → E d) y) q.val j| ≤ 2 * (D₀+1) := by
  change |inner ℝ q.val (fderiv ℝ (b : E d → E d) y (basis j))| ≤ _
  apply (abs_real_inner_le_norm _ _).trans
  refine mul_le_mul (norm_freq q).2 ?_ (norm_nonneg _) zero_le_two
  simpa [basis] using (fderiv ℝ (b : E d → E d) y).le_of_opNorm_le (hb.fderiv_bound y)
    (basis j)

theorem z_scale_cont (hb : ctrl D₀ b) {k : ℕ}
    (hw : Continuous (Function.uncurry (W k))) (j : I d) :
    Continuous (Function.uncurry (zScale b j W k)) := by
  have hd := hb.1.regular.continuous_fderiv (by simp)
  exact (continuous_snd.subtype_val.inner
    ((hd.comp continuous_fst).clm_apply (continuous_const (y := basis j)))).mul hw

theorem z_integrable (hG : GridData x r β amp L G) (hz : ∀ t, Valid n (z t))
    (hg : ctrl C g) (hb : ctrl D₀ b)
    (hW : ∀ k, k < n → Continuous (Function.uncurry (W k)))
    (i : Fin d.p) (l : Ind d) (j : I d) :
    Integrable (fun y => form g y l * G.read z i b (zScale b j W) y) :=
  hG.weak_integrable hz hb (fun k hk => z_scale_cont hb (hW k hk) j)
    ((continuous_apply l).comp hg.continuous_form) i

end HTPair
