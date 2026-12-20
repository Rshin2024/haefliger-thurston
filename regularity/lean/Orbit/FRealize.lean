import Orbit.FField

/-! Realizing one color of the grid and selecting a common positive amplitude. -/

noncomputable section
namespace HTOrbit.F
open Metric FiniteOrderTools.Rapid

variable {d : Shape} {n : ℕ} {G : Grid d n} {x : E d} {r β B δ L ε τ : ℝ}

/-- An actual supported diffeomorphism for any color with the common patch bounds. -/
theorem make_perm (h : Cells G x r β B) (i : Fin d.p) (z : Cell d n → Tone d)
    (hp : ∀ y, Patch (vector G z i) (G.tensor z i 1) (jetCap d B G.amp) τ ε y)
    (hs : jetCap d B G.amp ≤ 1/4)
    (hc : 2 * Critical.Calculus.cost (d.d+1) * jetCap d B G.amp ≤ 1)
    (hδ : jetCap d B G.amp ≤ δ) (hL : 1 ≤ L) (hR : ‖x‖+r ≤ L) :
    ∃ f : D d, (∀ y, f y = y + vector G z i y) ∧
      Critical.Small (d.d+1) (‖x‖+r) δ f ∧
      Critical.Shift.Supported (closedBall x r) f ∧ ctrl L f := by
  have hd : ContDiff ℝ (d.d+1) (vector G z i) :=
    contDiff_iff_contDiffAt.mpr fun y => (hp y).regular
  have hb : Size (vector G z i) (d.d+1) (jetCap d B G.amp) := fun y => (hp y).bound
  obtain ⟨f, hf, hfsmall, hfs, hfi⟩ :=
    small_perm _ x r _ hd hb hc hs (h.vector_out z i)
  exact ⟨f, hf, hfsmall.mono le_rfl hδ, hfs,
    hfsmall.mono hR (hs.trans ((by norm_num : (1:ℝ)/4 ≤ 1).trans hL)),
    hfi.mono hR (hc.trans hL)⟩

/-- One choice of amplitude suffices for the smallness and inverse estimates. -/
theorem amplitude (d : Shape) {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ 0 < jetCap d B a ∧ jetCap d B a ≤ 1/4 ∧
      2 * Critical.Calculus.cost (d.d+1) * jetCap d B a ≤ 1 ∧ jetCap d B a ≤ δ := by
  have hB0 := zero_lt_one.trans_le hB
  have hc := zero_lt_one.trans_le (Critical.Calculus.cost_ge (d.d+1))
  let K := min δ (min (1/4) (1/(2*Critical.Calculus.cost (d.d+1))))
  have hK : 0 < K := by unfold K; positivity
  have hs : K ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hm : K ≤ 1/(2*Critical.Calculus.cost (d.d+1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hp : K * (2*Critical.Calculus.cost (d.d+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hm
  refine ⟨K / ((2:ℝ)^(d.d+1)*B), by positivity, ?_⟩
  rw [jetCap, mul_div_cancel₀ _ (by positivity)]
  exact ⟨hK, hs, (mul_comm _ _).trans_le hp, min_le_left _ _⟩

end HTOrbit.F

