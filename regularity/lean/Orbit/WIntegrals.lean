import Orbit.WGridInterface
import Orbit.WObs
import Orbit.WSInterface
import Orbit.FTotal
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Continuous masked observations. The support of the first factor is
enough for integrability, so masks and weak test functions need no global bound. -/

noncomputable section
namespace HTOrbit.GridData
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

variable (hG : GridData x r β a L G)
include hG

private lemma compact_from_bumps (cg : ctrl Cg g)
    {f : Scalar d} (hoff : ∀ y, (∀ q, G.bump q (g y) = 0) → f y = 0) :
    HasCompactSupport f := by
  apply HasCompactSupport.intro ((isCompact_closedBall x r).image cg.2.regular.continuous)
  intro y hy
  apply hoff
  intro q
  by_contra hn
  exact hy ⟨g y,hG.loc q (subset_tsupport _ hn),g.symm_apply_apply y⟩

theorem pulse_continuous (ht : Valid n t) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (q : Cell d n) (i : Fin d.p) :
    Continuous (G.pulse q t i g W) := by
  have hc := cg.1.regular.continuous
  exact (((continuous_const.mul ((hG.reg q).continuous.comp hc)).mul
    ((eval_cont t i).comp hc)).mul (hW _ ht.idx))

theorem pulse_compact (cg : ctrl Cg g) (W : Weight d) (q : Cell d n) (t : Tone d)
    (i : Fin d.p) : HasCompactSupport (G.pulse q t i g W) := by
  apply hG.compact_from_bumps cg
  intro y hy
  simp [Grid.pulse, hy q]

theorem pulse_integrable (ht : Valid n t) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (q : Cell d n) (i : Fin d.p) :
    Integrable (G.pulse q t i g W) :=
  (hG.pulse_continuous ht cg hW q i).integrable_of_hasCompactSupport
    (hG.pulse_compact cg W q t i)

theorem pulse_mul_integrable (ht : Valid n t) (cg : ctrl Cg g) (ch : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (W k)) (hV : ∀ k, k < n → Continuous (V k))
    (q : Cell d n) (i j : Fin d.p) :
    Integrable (fun y => G.pulse q t i g W y * G.pulse q t j h V y) :=
  ((hG.pulse_continuous ht cg hW q i).mul
    (hG.pulse_continuous ht ch hV q j)).integrable_of_hasCompactSupport
      (hG.pulse_compact cg W q t i).mul_right

theorem read_continuous (hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (i : Fin d.p) :
    Continuous (G.read z i g W) :=
  continuous_finsetSum _ fun q _ => hG.pulse_continuous (hz q) cg hW q i

theorem read_compact (cg : ctrl Cg g) (W : Weight d) (z : Cell d n → Tone d)
    (i : Fin d.p) : HasCompactSupport (G.read z i g W) := by
  apply hG.compact_from_bumps cg
  intro y hy
  simp [Grid.read, hy]

theorem read_integrable (hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) (i : Fin d.p) :
    Integrable (G.read z i g W) :=
  (hG.read_continuous hz cg hW i).integrable_of_hasCompactSupport
    (hG.read_compact cg W z i)

theorem read_mul_integrable (hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g) (ch : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (W k)) (hV : ∀ k, k < n → Continuous (V k))
    (i j : Fin d.p) :
    Integrable (fun y => G.read z i g W y * G.read z j h V y) :=
  ((hG.read_continuous hz cg hW i).mul
    (hG.read_continuous hz ch hV j)).integrable_of_hasCompactSupport
      (hG.read_compact cg W z i).mul_right

theorem weak_integrable (hz : ∀ q, Valid n (z q)) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) {w : Scalar d} (hw : Continuous w) (i : Fin d.p) :
    Integrable (fun y => w y * G.read z i g W y) :=
  (hw.mul (hG.read_continuous hz cg hW i)).integrable_of_hasCompactSupport
    (hG.read_compact cg W z i).mul_left

theorem target_integrable (cg : ctrl Cg g) (ch : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (W k)) (hV : ∀ k, k < n → Continuous (V k))
    (k : Fin n) : Integrable (fun y =>
    (G.total (g y))^2 * near n k.val (g y) (h y) * W k.val y * V k.val y) := by
  have hn : Continuous (fun y => near n k.val (g y) (h y)) := by
    have hg := cg.1.regular.continuous
    have hh := ch.1.regular.continuous
    unfold near
    exact continuous_const.max (continuous_const.sub
      ((continuous_const.mul (hg.dist hh)).div_const _))
  apply (((((hG.total_cont.comp cg.1.regular.continuous).pow 2).mul hn).mul
    (hW k k.isLt)).mul (hV k k.isLt)).integrable_of_hasCompactSupport
  apply hG.compact_from_bumps cg
  intro y hy
  simp [Grid.total, hy]

theorem meanGram_integrable {Ω : Type} [Fintype Ω] {C η : ℝ} {u : Fin n → Ω → Tone d}
    (hl : ToneLaw n C η u) (cg : ctrl Cg g) (ch : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (W k)) (hV : ∀ k, k < n → Continuous (V k))
    (i j : Fin d.p) : Integrable (G.meanGram u i j g h W V) := by
  unfold Grid.meanGram avg
  apply integrable_finsetSum
  intro q _
  apply Integrable.div_const
  apply integrable_finsetSum
  intro k _
  apply Integrable.div_const
  apply integrable_finsetSum
  intro b _
  exact hG.pulse_mul_integrable (hl.valid k b) cg ch hW hV q i j

end HTOrbit.GridData
