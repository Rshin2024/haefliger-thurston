import Pair.ZIntegrated
import Pair.ZError

/-! Passing from finite Lipschitz templates to arbitrarily approximable
profiles. The transfer estimate is uniform in the stage and the band. -/
noncomputable section
namespace HTPair
open MeasureTheory Filter
open scoped Topology ContDiff

variable {d : Shape} {x : E d} {r β amp L : ℝ}
    {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)} {z : ∀ m, Cell d (N m) → Tone d}
    {g b : Maps d} {W : ℕ → Mask d}

private lemma z_three_errors {u v u' v' ε : ℝ}
    (h₁ : |u-u'| ≤ ε/4) (h₂ : |v-v'| ≤ ε/4) (h₃ : |u'-v'| < ε/2) :
    |u-v| < ε := by
  obtain ⟨h₁a,h₁b⟩ := abs_le.mp h₁
  obtain ⟨h₂a,h₂b⟩ := abs_le.mp h₂
  obtain ⟨h₃a,h₃b⟩ := abs_lt.mp h₃
  rw [abs_lt]
  constructor <;> linarith

theorem z_approx (hL : 1 ≤ L) (hN : Tendsto N atTop atTop)
    (hG : ∀ m, GridData x r β amp L (G m)) (hz : ∀ m q, Valid (N m) (z m q))
    (hg : uniformD g) (hb : uniformD b) (hW : Approximable N G W)
    (i : Fin d.p) (l : Ind d) (p : Fin d.d) (j : I d) :
    Tendsto (fun m =>
      zObs (G m) (z m) i (g m) (b m) (W m) l j -
      zObs (G m) (z m) i (g m) (b m) (W m) (Function.update l p j) (l p))
      atTop (𝓝 0) := by
  obtain ⟨R,B,hR,hB,h⟩ := z_error hG hz hg hb
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let δ := (ε/4) / B
  have hδ : 0 < δ := by unfold δ; positivity
  have heq : B * δ = ε / 4 := mul_div_cancel₀ _ hB.ne'
  obtain ⟨C,J,V,hC,hV,ha⟩ := hW.approx R δ hR hδ
  have hi := z_integrated hL hN hG hz hg hb hC hV i l p j
  filter_upwards [Metric.tendsto_nhds.mp hi (ε/2) (by positivity)] with m hm
  rw [Real.dist_eq, sub_zero] at hm ⊢
  have hd := h m (W m) (V m) δ hδ (hW.cont m)
    (fun k _ => (hV m).cont (hG m) k) (ha m) i
  simp only [heq] at hd
  exact z_three_errors (hd l j) (hd (Function.update l p j) (l p)) hm

end HTPair
