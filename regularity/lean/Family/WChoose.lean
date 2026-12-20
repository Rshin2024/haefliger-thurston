import Family.WMatch
import Family.WVolume
import Mathlib.Analysis.SpecificLimits.Basic

/-! Choose a sufficiently fine grid independently at every observation level.
The mass test reserves half of the common lower bound from the inner balls. -/

noncomputable section
namespace HTFamily
open Filter MeasureTheory
open scoped Topology

variable {d : ℕ}

private def mass_probe (d : ℕ) {C : ℝ} (hC : 1 ≤ C) : ProbeCfg d C := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hs : Critical.Small (d+1) C C (1 : D d) := by
    refine ⟨Critical.Shift.Supported.one _, contDiff_id, contDiff_id, ?_⟩
    change FiniteOrderTools.Rapid.Size ((id : E d → E d) - id) (d+1) C
    rw [sub_self]
    intro x i _
    simpa only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero] using hc
  have hf : ctrl C (1 : D d) := ⟨hs, by simpa only [inv_one] using hs⟩
  refine ⟨1, 1, fun _ => 0, hf, hf, fun _ => ?_, fun x y => ?_⟩
  · simpa using hc
  · simpa using mul_nonneg hc (dist_nonneg (x := x) (y := y))

private lemma center_other {n : ℕ} (G : Grid d n) (k : ObsKind d) (hk : k ≠ .mass) :
    centerObs G k = 0 := by
  cases k <;> simp [centerObs, centerPt] at hk ⊢

private lemma level_err {U : Probe d} (h : ∀ (m : ℕ) y, ‖U m y‖ ≤ ((m:ℝ)+1)⁻¹) :
    err U := by
  have hl : Tendsto (fun m : ℕ => ((m:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro ε hε
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with m hm
  exact fun y => (h m y).trans (le_of_lt hm)

private lemma choose_level [NeZero d] (hp : GridPick d)
    {x : E d} {r δ β a L : ℝ} (hr : 0 < r) (hβ : 0 < β) (ha : 0 < a) (hL : 1 ≤ L)
    (grids : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ G : Grid d n, GridOK x r δ β ε a L G)
    (m : ℕ) :
    ∃ (n : ℕ) (G : Grid d n) (z : Cell d n → Tone d) (f g : D d),
      m ≤ n ∧ GridData x r β a L G ∧ (∀ i, Valid n (z i)) ∧
      FitPair x r δ f g ∧ ctrl L f ∧ ctrl L g ∧
      a^2 / 8 * baseMass d β ≤ (∫ y, (G.wave z 0 y)^2) ∧
      (∀ y, ‖form f y - G.tensor z 0 1 y‖ ≤ ((m:ℝ)+1)⁻¹) ∧
      (∀ y, ‖form g y - G.tensor z 1 1 y‖ ≤ ((m:ℝ)+1)⁻¹) ∧
      ∀ (p : ProbeCfg d ((m:ℝ)+1)) (k : ObsKind d), k ≠ .mass →
        |obs p k G z| ≤ ((m:ℝ)+1)⁻¹ := by
  let e := a^2 / 8 * baseMass d β
  let ε := ((m:ℝ)+1)⁻¹
  have he : 0 < e := mul_pos (by positivity) (baseMass_pos d hβ)
  have hε : 0 < ε := by unfold ε; positivity
  have hC : (1:ℝ) ≤ (m:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hpick := hp x r β a L ((m:ℝ)+1) (min e ε) hr hβ ha hL hC (lt_min he hε)
  obtain ⟨n, hmn, ⟨G, hG⟩, hn⟩ :=
    ((eventually_ge_atTop m).and ((grids ε hε).and hpick)).exists
  obtain ⟨z, hz, hobs⟩ := hn G hG.toGridData
  obtain ⟨f, g, hfit, hcf, hcg, herrL, herrR⟩ := hG.realize z hz
  refine ⟨n, G, z, f, g, hmn, hG.toGridData, hz, hfit, hcf, hcg, ?_, herrL, herrR, ?_⟩
  · have hm := (abs_le.mp ((hobs (mass_probe d hC) .mass).trans (min_le_left _ _))).1
    change -e ≤ (∫ y, (G.wave z 0 y)^2) - centerObs G .mass at hm
    unfold e at hm
    linarith only [hm, grid_mass hG.toGridData hβ]
  · intro p k hk
    have hb := (hobs p k).trans (min_le_right _ _)
    rw [center_other G k hk, sub_zero] at hb
    exact hb

theorem choose_matches {d : ℕ} [NeZero d] (hg : GridExists d) (hp : GridPick d) :
    Matches d := by
  intro x r δ hr hδ
  obtain ⟨β, a, L, hβ, ha, hL, grids⟩ := hg x r δ hr hδ
  choose N G z f g hlarge hgd hz hfit hcf hcg hmass herrL herrR htests
    using choose_level hp hr hβ ha hL grids
  refine ⟨β, a, L, a^2 / 8 * baseMass d β, N, G, z, f, g, hβ, ha, hL,
    mul_pos (by positivity) (baseMass_pos d hβ), ?_, hgd, hz, hfit,
    ⟨L, hL, hcf⟩, ⟨L, hL, hcg⟩, hmass, ?_, ?_, htests⟩
  · exact tendsto_atTop_mono (f := id) hlarge tendsto_id
  · apply level_err
    exact herrL
  · apply level_err
    exact herrR

end HTFamily
