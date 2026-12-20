import Family.FField
import Family.FCells

/-! # Realizing a colored grid by two actual diffeomorphisms

Choose one small, positive amplitude before any error tolerance. The cutoff
derivatives cost powers of H^8, while the phase has frequency at least H^10.
All errors below the leading derivative can therefore be made arbitrarily
small by taking H large. -/

noncomputable section
namespace HTFamily.F
open Metric Filter FiniteOrderTools.Rapid
open scoped Topology ContDiff

variable {d n : ℕ} [NeZero d] {G : Grid d n} {x : E d} {r β B δ L ε τ : ℝ}

private lemma make_perm (h : Cells G x r β B) (i : Fin 2) (z : Cell d n → Tone d)
    (hp : ∀ y, Patch (vector G z i) (G.tensor z i 1) (jetCap d B G.amp) τ ε y)
    (hs : jetCap d B G.amp ≤ 1/4)
    (hc : 2 * Critical.Calculus.cost (d+1) * jetCap d B G.amp ≤ 1)
    (hδ : jetCap d B G.amp ≤ δ) (hL : 1 ≤ L) (hR : ‖x‖+r ≤ L) :
    ∃ f : D d, (∀ y, f y = y + vector G z i y) ∧
      Critical.Small (d+1) (‖x‖+r) δ f ∧
      Critical.Shift.Supported (closedBall x r) f ∧ ctrl L f := by
  have hd : ContDiff ℝ (d+1) (vector G z i) :=
    contDiff_iff_contDiffAt.mpr fun y => (hp y).regular
  have hb : Size (vector G z i) (d+1) (jetCap d B G.amp) := fun y => (hp y).bound
  obtain ⟨f, hf, hfsmall, hfs, hfi⟩ :=
    small_perm _ x r _ hd hb hc hs (h.vector_out z i)
  exact ⟨f, hf, hfsmall.mono le_rfl hδ, hfs,
    hfsmall.mono hR (hs.trans ((by norm_num : (1:ℝ)/4 ≤ 1).trans hL)),
    hfi.mono hR (hc.trans hL)⟩

private lemma amplitude (d : ℕ) {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ 0 < jetCap d B a ∧ jetCap d B a ≤ 1/4 ∧
      2 * Critical.Calculus.cost (d+1) * jetCap d B a ≤ 1 ∧ jetCap d B a ≤ δ := by
  have hB0 := zero_lt_one.trans_le hB
  have hc := zero_lt_one.trans_le (Critical.Calculus.cost_ge (d+1))
  let K := min δ (min (1/4) (1/(2*Critical.Calculus.cost (d+1))))
  have hK : 0 < K := by unfold K; positivity
  have hs : K ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hm : K ≤ 1/(2*Critical.Calculus.cost (d+1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hp : K * (2*Critical.Calculus.cost (d+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hm
  refine ⟨K / ((2:ℝ)^(d+1)*B), by positivity, ?_⟩
  rw [jetCap, mul_div_cancel₀ _ (by positivity)]
  exact ⟨hK, hs, (mul_comm _ _).trans_le hp, min_le_left _ _⟩

private lemma thresholds (K : ℝ) (hτ : 0 < τ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, K ≤ τ * wh n ^ 10 ∧ K ≤ ε * wh n ^ 2 := by
  have hlim : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hlim.eventually (eventually_ge_atTop (K/τ)),
    hlim.eventually (eventually_ge_atTop (K/ε))] with n hn hm
  have h1 : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  constructor
  · rw [mul_comm]
    exact (div_le_iff₀ hτ).mp (hn.trans (le_self_pow₀ h1 (by decide)))
  · rw [mul_comm]
    exact (div_le_iff₀ he).mp (hm.trans (le_self_pow₀ h1 (by decide)))

/-- Uniform over all valid tone assignments, with the same amplitude and
support and derivative controls throughout the sequence. -/
theorem grid_exists {d : ℕ} [NeZero d] : GridExists d := by
  intro x r δ hr hd
  obtain ⟨β, B, hβ, hB, build⟩ := cells_exists x r hr
  obtain ⟨a, ha, hK, hs, hc, hδ⟩ := amplitude d hB hd
  let L := max (‖x‖ + r) (max B (2 * β))
  have hR : ‖x‖ + r ≤ L := le_max_left _ _
  have hBL : B ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hβL : 2 * β ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hL := hB.trans hBL
  refine ⟨β, a, L, hβ, ha, hL, ?_⟩
  intro ε he
  obtain ⟨τ, ht, hlog⟩ := patch_approx d (jetCap d B a) ε hK he
  filter_upwards [thresholds (jetCap d B a) ht (half_pos he)] with n hn
  obtain ⟨G, hG, h⟩ := build a n
  rw [← hG] at ha hs hc hδ hlog hn ⊢
  refine ⟨G, h.data hBL hβL, ?_⟩
  intro z hz
  have hp := h.patch hB ha.le ht (half_pos he) hn.1 hn.2 z hz
  obtain ⟨f, hf, sf, pf, cf⟩ := make_perm h 0 z (hp 0) hs hc hδ hL hR
  obtain ⟨g, hg, sg, pg, cg⟩ := make_perm h 1 z (hp 1) hs hc hδ hL hR
  have disj (y : E d) : f y = y ∨ g y = y := by
    rcases h.vector_pair z y with hy | hy
    · exact Or.inl (by rw [hf y, hy, add_zero])
    · exact Or.inr (by rw [hg y, hy, add_zero])
  exact ⟨f, g, ⟨sf, sg, pf, pg, disj⟩, cf, cg, fun y => hlog _ _ f y hf (hp 0 y),
    fun y => hlog _ _ g y hg (hp 1 y)⟩

end HTFamily.F

