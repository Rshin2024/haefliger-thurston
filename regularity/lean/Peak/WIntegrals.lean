import Peak.WGridInterface
import Peak.WObs
import Peak.WSInterface
import Peak.WAvgs
import Peak.RMatrixCore
import Peak.FTotal
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Continuity and support of masked cell functions and their finite sums.
Only the weights on the valid bands have to be continuous. -/
noncomputable section
namespace Peak.GridData
open Metric MeasureTheory

variable {d : Shape} {n : ℕ} {x : E d} {r β a L Cg Ch : ℝ}
    {G : Grid d n} {g h : D d} {W V : Weight d}
    {t : Tone d} {z : Cell d n → Tone d}

private lemma eval_cont (t : Tone d) (i : Fin d.p) : Continuous (t.eval i) := by
  unfold Tone.eval
  by_cases h : i = t.color
  · simp only [h, ↓reduceIte]
    fun_prop
  · simp only [h, ↓reduceIte]
    exact continuous_const

private lemma jac_cont (cg : ctrl Cg g) : Continuous (jac g) :=
  ContinuousLinearMap.continuous_det.comp (cg.1.regular.continuous_fderiv (by simp))

private lemma cov_cont (ht : Valid n t) (cg : ctrl Cg g) :
    Continuous (fun y => dual (trans (fderiv ℝ (g : E d → E d) y) t.θ)) := by
  have hv : Continuous (fun y => trans (fderiv ℝ (g : E d → E d) y) t.θ) := by
    simp_rw [r_trans_adjoint]
    exact (ContinuousLinearMap.adjoint.continuous.comp
      (cg.1.regular.continuous_fderiv (by simp))).clm_apply continuous_const
  unfold dual
  refine ((hv.norm.pow 2).inv₀ ?_).smul hv
  intro y
  apply pow_ne_zero
  intro h
  change ‖trans (fderiv ℝ (g : E d → E d) y) t.θ‖ = 0 at h
  have lo := cg.trans_lower y t.θ
  rw [ht.unit, h, mul_zero] at lo
  exact one_pos.not_ge lo

private lemma amp_cont (ht : Valid n t) (cg : ctrl Cg g) (l : Ind d) :
    Continuous (fun y => ampT (fderiv ℝ (g : E d → E d) y) t.θ l) := by
  apply (jac_cont cg).mul
  apply continuous_finsetProd
  intro j _
  exact (PiLp.continuous_apply 2 (fun _ : I d => ℝ) (l j)).comp (cov_cont ht cg)

private lemma dot_cont {f h : E d → Tensor d} (hf : Continuous f) (hh : Continuous h) :
    Continuous (fun y => dot (f y) (h y)) := by
  apply continuous_finsetSum
  intro l _
  exact ((continuous_apply l).comp hf).mul ((continuous_apply l).comp hh)

variable (hG : GridData x r β a L G)
include hG

private lemma compact_from_bumps {Y : Type} [Zero Y] (cg : ctrl Cg g)
    {f : E d → Y} (hoff : ∀ y, (∀ q, G.bump q (g y) = 0) → f y = 0) :
    HasCompactSupport f := by
  apply HasCompactSupport.intro ((isCompact_closedBall x r).image cg.2.regular.continuous)
  intro y hy
  apply hoff
  intro q
  by_contra hn
  exact hy ⟨g y,hG.loc q (subset_tsupport _ hn),g.symm_apply_apply y⟩

theorem mass_integrable (hW : ∀ k, k < n → Continuous (W k)) (k : Fin n) :
    Integrable (fun y => G.amp^2 * (G.total y)^2 * W k.val y / (2*(d.p:ℝ))) := by
  apply (((continuous_const.mul (hG.total_cont.pow 2)).mul (hW _ k.isLt)).div_const _).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall x r)
  intro y hy
  simp [hG.total_out y hy]

theorem pulse_continuous (ht : Valid n t) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (q : Cell d n) (i : Fin d.p) :
    Continuous (G.pulse q t i g W) := by
  have hc := cg.1.regular.continuous
  apply continuous_pi
  intro l
  exact (((continuous_const.mul ((hG.reg q).continuous.comp hc)).mul
    ((hW _ ht.idx).comp hc)).mul ((eval_cont t i).comp hc)).mul (amp_cont ht cg l)

theorem pulse_compact (cg : ctrl Cg g) (W : Weight d) (q : Cell d n) (t : Tone d)
    (i : Fin d.p) : HasCompactSupport (G.pulse q t i g W) := by
  apply hG.compact_from_bumps cg
  intro y hy
  funext l
  simp [Grid.pulse, hy q]

theorem pulse_integrable (ht : Valid n t) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (q : Cell d n) (i : Fin d.p) :
    Integrable (G.pulse q t i g W) :=
  (hG.pulse_continuous ht cg hW q i).integrable_of_hasCompactSupport
    (hG.pulse_compact cg W q t i)

theorem firstCell_continuous (ht : Valid n t) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (q : Cell d n) :
    Continuous (G.firstCell q t g W) := by
  have hc := cg.1.regular.continuous
  exact (((continuous_const.mul ((hG.reg q).continuous.comp hc)).mul
    ((hW _ ht.idx).comp hc)).mul (jac_cont cg)).mul ((cov_cont ht cg).norm.pow _)

theorem secondCell_continuous (ht : Valid n t) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (q : Cell d n) (i : Fin d.p) :
    Continuous (G.secondCell q t i g W) := by
  have hc := cg.1.regular.continuous
  exact (((((continuous_const.mul ((hG.reg q).continuous.comp hc)).pow 2).mul
    ((hW _ ht.idx).comp hc)).mul (((eval_cont t i).comp hc).pow 2)).mul
    ((jac_cont cg).pow 2)).mul ((cov_cont ht cg).norm.pow _)

theorem firstCell_integrable (ht : Valid n t) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (q : Cell d n) :
    Integrable (G.firstCell q t g W) := by
  apply (hG.firstCell_continuous ht cg hW q).integrable_of_hasCompactSupport
  apply hG.compact_from_bumps cg
  intro y hy
  simp [Grid.firstCell, hy q]

theorem secondCell_integrable (ht : Valid n t) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (q : Cell d n) (i : Fin d.p) :
    Integrable (G.secondCell q t i g W) := by
  apply (hG.secondCell_continuous ht cg hW q i).integrable_of_hasCompactSupport
  apply hG.compact_from_bumps cg
  intro y hy
  simp [Grid.secondCell, hy q]

theorem pulse_dot_integrable (ht : Valid n t) (cg : ctrl Cg g) (ch : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (W k)) (hV : ∀ k, k < n → Continuous (V k))
    (q : Cell d n) (i j : Fin d.p) :
    Integrable (fun y => dot (G.pulse q t i g W y) (G.pulse q t j h V y)) := by
  apply (dot_cont (hG.pulse_continuous ht cg hW q i)
    (hG.pulse_continuous ht ch hV q j)).integrable_of_hasCompactSupport
  apply hG.compact_from_bumps cg
  intro y hy
  simp [dot, Grid.pulse, hy q]

variable {Ω : Type} [Fintype Ω] {C η : ℝ} {u : Fin n → Ω → Tone d}

theorem meanGram_integrable (hl : ToneLaw n C η u) (cg : ctrl Cg g) (ch : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (W k)) (hV : ∀ k, k < n → Continuous (V k))
    (i j : Fin d.p) : Integrable (G.meanGram u i j g h W V) := by
  unfold Grid.meanGram
  apply integrable_finsetSum
  intro q _
  apply Peak.W.integrable_avg
  intro k
  apply Peak.W.integrable_avg
  intro b
  exact hG.pulse_dot_integrable (hl.valid k b) cg ch hW hV q i j

theorem meanFirst_integrable (hl : ToneLaw n C η u) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) :
    Integrable (G.meanFirst u g W) := by
  unfold Grid.meanFirst
  apply integrable_finsetSum
  intro q _
  apply Peak.W.integrable_avg
  intro k
  apply Peak.W.integrable_avg
  intro b
  exact hG.firstCell_integrable (hl.valid k b) cg hW q

theorem meanSecond_integrable (hl : ToneLaw n C η u) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (i : Fin d.p) :
    Integrable (G.meanSecond u i g W) := by
  unfold Grid.meanSecond
  apply integrable_finsetSum
  intro q _
  apply Peak.W.integrable_avg
  intro k
  apply Peak.W.integrable_avg
  intro b
  exact hG.secondCell_integrable (hl.valid k b) cg hW q i

theorem probe_continuous (hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (i : Fin d.p) :
    Continuous (G.probe z i g W) := by
  have hc := cg.1.regular.continuous
  apply continuous_pi
  intro l
  apply (jac_cont cg).mul
  apply continuous_finsetSum
  intro q _
  refine ((((continuous_const.mul ((hG.reg q).continuous.comp hc)).mul
    ((hW _ (hz q).idx).comp hc)).mul ((eval_cont (z q) i).comp hc)).mul ?_)
  apply continuous_finsetProd
  intro j _
  exact (PiLp.continuous_apply 2 (fun _ : I d => ℝ) (l j)).comp (cov_cont (hz q) cg)

theorem probe_compact (_hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g)
    (_hW : ∀ k, k < n → Continuous (W k)) (i : Fin d.p) :
    HasCompactSupport (G.probe z i g W) := by
  apply hG.compact_from_bumps cg
  intro y hy
  funext l
  simp [Grid.probe, hy]

theorem probe_integrable (hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (i : Fin d.p) :
    Integrable (G.probe z i g W) :=
  (hG.probe_continuous hz cg hW i).integrable_of_hasCompactSupport
    (hG.probe_compact hz cg hW i)

theorem probe_dot_integrable (hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g) (ch : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (W k)) (hV : ∀ k, k < n → Continuous (V k))
    (i j : Fin d.p) :
    Integrable (fun y => dot (G.probe z i g W y) (G.probe z j h V y)) := by
  apply (dot_cont (hG.probe_continuous hz cg hW i)
    (hG.probe_continuous hz ch hV j)).integrable_of_hasCompactSupport
  apply hG.compact_from_bumps cg
  intro y hy
  simp [dot, Grid.probe, hy]

theorem first_continuous (hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) :
    Continuous (fun y => ∑ q, G.firstCell q (z q) g W y) :=
  continuous_finsetSum _ fun q _ => hG.firstCell_continuous (hz q) cg hW q

theorem first_compact (_hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g)
    (_hW : ∀ k, k < n → Continuous (W k)) :
    HasCompactSupport (fun y => ∑ q, G.firstCell q (z q) g W y) := by
  apply hG.compact_from_bumps cg
  intro y hy
  simp [Grid.firstCell, hy]

theorem first_integrable (hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) :
    Integrable (fun y => ∑ q, G.firstCell q (z q) g W y) :=
  integrable_finsetSum _ fun q _ => hG.firstCell_integrable (hz q) cg hW q

theorem second_continuous (hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (i : Fin d.p) :
    Continuous (fun y => ∑ q, G.secondCell q (z q) i g W y) :=
  continuous_finsetSum _ fun q _ => hG.secondCell_continuous (hz q) cg hW q i

theorem second_compact (_hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g)
    (_hW : ∀ k, k < n → Continuous (W k)) (i : Fin d.p) :
    HasCompactSupport (fun y => ∑ q, G.secondCell q (z q) i g W y) := by
  apply hG.compact_from_bumps cg
  intro y hy
  simp [Grid.secondCell, hy]

theorem second_integrable (hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (i : Fin d.p) :
    Integrable (fun y => ∑ q, G.secondCell q (z q) i g W y) :=
  integrable_finsetSum _ fun q _ => hG.secondCell_integrable (hz q) cg hW q i

end Peak.GridData
