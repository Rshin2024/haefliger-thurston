import Family.WMatch
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform bounds and diagonal limits of the matched grid experiments. -/

noncomputable section
namespace HTFamily
open Metric MeasureTheory Filter
open scoped Topology NNReal

variable {d : ℕ} {x : E d} {r δ β a L e C : ℝ}

/-- Test the tensor bounds for one controlled map without imposing a weight. -/
private def limit_cfg (hc : 1 ≤ C) {g : D d} (hg : ctrl C g) : ProbeCfg d C :=
  ⟨g,g,fun _ => 0,hg,hg,
    fun _ => by rw [abs_zero]; exact zero_le_one.trans hc,
    fun _ _ => by rw [sub_self, abs_zero]; exact mul_nonneg (zero_le_one.trans hc) dist_nonneg⟩

/-- Identify the Gram observation as a difference of integrals. The tensor term is
integrable by compact support. The envelope already gives integrability of the
difference, so their subtraction integrates the scalar term as well. -/
private lemma limit_gram (env : Envelope d) (hr : 0 < r) (ha : 0 < a)
    {n : ℕ} {G : Grid d n} {z : Cell d n → Tone d}
    (hG : GridData x r β a L G) (hz : ∀ j, Valid n (z j))
    (hc : 1 ≤ C) (p : ProbeCfg d C) (i j : Fin 2) :
    obs p (.gram i j) G z =
      (∫ y, p.w y * dot (G.tensor z i p.g y) (G.tensor z j p.h y)) -
      (if i = j then
       (∫ y, p.w y * (Real.sqrt (jac p.g y) * G.wave z 0 (p.g y)) *
          (Real.sqrt (jac p.h y) * G.wave z 0 (p.h y))) else 0) := by
  obtain ⟨b,_,hb⟩ := env C a hc ha
  have hp := hb hr hG p z hz
  have hq := hb hr hG (limit_cfg hc p.ch) z hz
  have hw : LipschitzWith (⟨C,zero_le_one.trans hc⟩ : ℝ≥0) p.w := by
    apply LipschitzWith.of_dist_le_mul
    intro y y'
    rw [Real.dist_eq]
    exact p.lw y y'
  let t := fun y => p.w y * dot (G.tensor z i p.g y) (G.tensor z j p.h y)
  let s := fun y => p.w y * (Real.sqrt (jac p.g y) * G.wave z 0 (p.g y)) *
    (Real.sqrt (jac p.h y) * G.wave z 0 (p.h y))
  have ht : Integrable t := by
    have hj : Continuous (G.tensor z j p.h) := hq.tc j
    have ct : Continuous t := by
      apply hw.continuous.mul
      unfold dot
      exact continuous_finsetSum _ fun l _ =>
        ((continuous_apply l).comp (hp.tc i)).mul ((continuous_apply l).comp hj)
    apply ct.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0:E d) (waveRadius x r C))
    intro y hy
    rw [mem_closedBall_zero_iff, not_le] at hy
    simp [t, hp.toff i y hy, dot]
  change (∫ y, pt p (.gram i j) G z y) =
    (∫ y, t y) - (if i = j then (∫ y, s y) else 0)
  by_cases hij : i = j
  · have hs : s = fun y => t y - pt p (.gram i j) G z y := by
      funext y
      simp [s, t, pt, hij]
    rw [ite_eq_left hij, hs, integral_sub ht (hp.int _), sub_sub_cancel]
  · simp [pt, hij, t]

variable {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)}
  {z : ∀ m, Cell d (N m) → Tone d} {f g : Maps d}

/-- Every uniformly controlled family of probes fits the growing bounds eventually. -/
private lemma match_decay (hs : Chosen x r δ β a L e N G z f g)
    (k : ObsKind d) (hk : k ≠ .mass) {g₁ g₂ : Maps d} {w : Weight d}
    (hg₁ : uniformD g₁) (hg₂ : uniformD g₂) (hw : lip w)
    {F : ℕ → ℝ}
    (hF : ∀ (m : ℕ) (p : ProbeCfg d ((m:ℝ)+1)), p.g = g₁ m → p.h = g₂ m → p.w = w m →
        F m = obs p k (G m) (z m)) : Tendsto F atTop (𝓝 0) := by
  obtain ⟨A,_,hA⟩ := hg₁
  obtain ⟨B,_,hB⟩ := hg₂
  obtain ⟨D₀,_,hD,hl⟩ := hw
  have grow : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : ∀ᶠ m : ℕ in atTop, |F m| ≤ ((m:ℝ)+1)⁻¹ := by
    filter_upwards [grow.eventually (eventually_ge_atTop A),
      grow.eventually (eventually_ge_atTop B), grow.eventually (eventually_ge_atTop D₀)]
      with m h₁ h₂ h₃
    have ha : A ≤ (m:ℝ)+1 := h₁.trans (le_add_of_nonneg_right zero_le_one)
    have hb : B ≤ (m:ℝ)+1 := h₂.trans (le_add_of_nonneg_right zero_le_one)
    have hd : D₀ ≤ (m:ℝ)+1 := h₃.trans (le_add_of_nonneg_right zero_le_one)
    let p : ProbeCfg d ((m:ℝ)+1) :=
      ⟨g₁ m,g₂ m,w m,
       ⟨(hA m).1.mono ha ha, (hA m).2.mono ha ha⟩,
       ⟨(hB m).1.mono hb hb, (hB m).2.mono hb hb⟩,
       fun y => (hD m y).trans hd,
       fun y y' => (hl m y y').trans (mul_le_mul_of_nonneg_right hd dist_nonneg)⟩
    rw [hF m p rfl rfl rfl]
    exact hs.tests m p k hk
  have hlim : Tendsto (fun m : ℕ => ((m:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hneg : Tendsto (fun m : ℕ => -((m:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using hlim.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hlim
    (he.mono fun _ h => (abs_le.mp h).1) (he.mono fun _ h => (abs_le.mp h).2)

theorem match_generator {d : ℕ} [NeZero d] (hm : Matches d) (env : Envelope d)
    (rule : WaveRule d) : Generator d := by
  intro x r δ hr hδ
  obtain ⟨β,a,L,e,N,G,z,f,g,hβ,ha,hL,he,hs⟩ := hm x r δ hr hδ
  let Z : Weight d := fun m => (G m).wave (z m) 0
  let T := batchT N G z
  have scalar : signal Z := by
    obtain ⟨C,hC,hf⟩ := hs.cf
    obtain ⟨b,_,hb⟩ := env C a hC ha
    have data (m : ℕ) := hb hr (hs.gd m) (limit_cfg hC (hf m)) (z m) (hs.val m)
    refine ⟨fun m => (data m).wc 0, max 1 (max a (‖x‖+r)), le_max_left _ _, ?_, ?_⟩
    · exact fun m y => ((data m).ws 0 y).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact fun m y hy => (data m).wo 0 y
        (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hy)
  have regular : ∀ i b, uniformD b → good (T i b) := by
    intro i b h
    obtain ⟨C,hC,hb⟩ := h
    obtain ⟨B,_,hB⟩ := env C a hC ha
    have data (m : ℕ) := hB hr (hs.gd m) (limit_cfg hC (hb m)) (z m) (hs.val m)
    refine ⟨fun m => (data m).tc i, max 1 (max B (waveRadius x r C)), le_max_left _ _, ?_, ?_⟩
    · exact fun m y => ((data m).ts i y).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact fun m y hy => (data m).toff i y
        (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hy)
  have weak : ∀ i b w l, uniformD b → lip w →
      Tendsto (fun m => ∫ y, w m y * T i b m y l) atTop (𝓝 0) := by
    intro i b w l hb hw
    apply match_decay hs (.weak i l) (by intro h; cases h) hb hb hw
    intro m p h₁ _ hp
    unfold obs pt
    rw [h₁, hp]
    rfl
  refine ⟨f,g,hs.cf,hs.cg,hs.small,Z,T,⟨⟨scalar,⟨e,he,Eventually.of_forall hs.nonzero⟩,
    regular,?_,weak,?_⟩,hs.errL,hs.errR⟩⟩
  · intro i j b b' w hb hb' hw
    apply match_decay hs (.gram i j) (by intro h; cases h) hb hb' hw
    intro m p h₁ h₂ hp
    rw [limit_gram env hr ha (hs.gd m) (hs.val m) (by simp) p i j, h₁, h₂, hp]
    rfl
  · exact rule hr hβ ha hL hs.large hs.gd hs.val regular weak

end HTFamily
