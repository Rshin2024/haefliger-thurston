import NearbyPath

/-! Propagation along a compactly supported smooth isotopy needs no
regularity of the target predicate. -/
noncomputable section
namespace HaefligerThurston.Nearby
open Rapid Shifts Filter Metric Set Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {p : ℝ → Diff E} {r ε : ℝ} {g : Diff E}

lemma increments (h : Isotopy g p r) (hp : 0 < ε) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, Rapid.gauge (p s * (p t)⁻¹) 1 ≤ ε ∧
      Rapid.gauge (p t * (p s)⁻¹) 1 ≤ ε := by
  have f : ContDiff ℝ ∞ (fun z : ℝ × E => (p z.1 * (p t)⁻¹) • z.2) := by
    simp only [mul_smul]
    exact h.forward.comp (contDiff_fst.prodMk ((Rapid.smooth (p t)⁻¹).comp contDiff_snd))
  have k : ContDiff ℝ ∞ (fun z : ℝ × E => (p t * (p z.1)⁻¹) • z.2) := by
    simp only [mul_smul]
    exact (Rapid.smooth (p t)).comp h.inverse
  exact (small_family (fun s => p s * (p t)⁻¹) f
    (fun s => (h.inside s).mul (h.inside t).inv) (t:=t) (mul_inv_cancel _) hp).and
      (small_family (fun s => p t * (p s)⁻¹) k
        (fun s => (h.inside t).mul (h.inside s).inv) (t:=t) (mul_inv_cancel _) hp)

theorem propagate (P : Diff E → Prop) (one : P 1)
    (mul : ∀ g h, P g → P h → P (g*h))
    (hp : 0 < ε) (small : ∀ x, Rapid.gauge x 1 ≤ ε → P x) (h : Isotopic g) :
    P g := by
  obtain ⟨p,r,e⟩ := h
  have b : P (p 0) := (e.start 0 le_rfl).symm ▸ one
  suffices v : ∀ t, P (p t) from (e.finish 1 le_rfl) ▸ v 1
  apply Paths.propagate (P:=fun t => P (p t)) 0 b
  intro t
  filter_upwards [increments e hp t] with s hs
  constructor
  · intro z
    simpa only [inv_mul_cancel_right] using mul _ _ (small _ hs.1) z
  · intro z
    simpa only [inv_mul_cancel_right] using mul _ _ (small _ hs.2) z

end HaefligerThurston.Nearby
