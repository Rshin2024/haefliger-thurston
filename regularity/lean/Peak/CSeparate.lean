import Peak.CSeparatePoint
import Peak.CSeparateActor
import Peak.CSeparateMask
import Peak.CSeparateIntegral

/-! # The conditional Gram integral vanishes for separated probes -/

namespace Peak
open Filter MeasureTheory
open scoped Topology

variable {d : Shape} {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)}
    {x₀ : E d} {r β amp L : ℝ} {C η : ℕ → ℝ}
    {Ω : ℕ → Type} [∀ m, Fintype (Ω m)]
    {u : ∀ m, Fin (N m) → Ω m → Tone d}

theorem Separated.meanGram {g h : Maps d} {W V : ℕ → Weight d}
    (hs : Separated N g h W V) (hg : uniformD g) (hh : uniformD h)
    (hW : Slow N W) (hV : Slow N V)
    (hG : ∀ m, GridData x₀ r β amp L (G m))
    (hC : Tendsto C atTop atTop) (hη : Tendsto η atTop (𝓝 0)) (hpos : ∀ m, 0 < η m)
    (hu : ∀ m, ToneLaw (N m) (C m) (η m) (u m)) (i j : Fin d.p) :
    Tendsto (fun m => ∫ x, (G m).meanGram (u m) i j (g m) (h m) (W m) (V m) x)
      atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hg.pullback_ball x₀ r
  have ht : Tendsto (fun m => amp^2 * η m) atTop (𝓝 0) := by
    simpa only [mul_zero] using hη.const_mul (amp^2)
  apply integral_zero_of_ball_bound _ R _ ht
  · unfold Separated at hs
    filter_upwards [hs, hg.separation_controls hh hC] with m hm hc x
    obtain ⟨ha, hb, hd⟩ := hc x
    exact Grid.meanGram_separated_le (hG m) (hu m) (hpos m).le i j _ _ _ _ x
      ha hb hd (fun k => hW.bound m k _) (fun k => hV.bound m k _) (hm x)
  · intro m x hx
    exact Grid.meanGram_off (hG m) (u m) i j (g m) (h m) (W m) (V m) x
      (fun hy => hx (hR m x hy))

namespace Masks

variable {ι : Type} [Fintype ι] {A : ι → Maps d} {μ : ℝ}

/-- Two distinct selected representatives cannot occur at sufficiently
close preimages, even on different mask labels. -/
theorem mean_cross (P : Masks A N G μ) (hN : Tendsto N atTop atTop)
    (hA : ∀ a, uniformD (A a)) (hG : ∀ m, GridData x₀ r β amp L (G m))
    (hC : Tendsto C atTop atTop) (hη : Tendsto η atTop (𝓝 0)) (hpos : ∀ m, 0 < η m)
    (hu : ∀ m, ToneLaw (N m) (C m) (η m) (u m))
    (i : Fin d.p) (l k : P.L) (a b : ι)
    (ha : P.rep l a = a) (hb : P.rep k b = b) (hne : a ≠ b) :
    Tendsto (fun m => ∫ x, (G m).meanGram (u m) i i (A a m)⁻¹ (A b m)⁻¹
      (P.w l m) (P.w k m) x) atTop (𝓝 0) :=
  (P.separated_cross hN hA l k a b ha hb hne).meanGram
    (hA a).inv (hA b).inv (P.slow l) (P.slow k) hG hC hη hpos hu i i

private theorem unmasked_slow : Slow N (fun _ => (1 : Weight d)) := by
  exact ⟨by simp, fun _ => 0, tendsto_const_nhds, by simp⟩

/-- The witness at the identity has zero limiting pairing with a masked
representative outside its identity class. -/
theorem mean_miss (P : Masks A N G μ) (hN : Tendsto N atTop atTop)
    (hA : ∀ a, uniformD (A a)) (hG : ∀ m, GridData x₀ r β amp L (G m))
    (hC : Tendsto C atTop atTop) (hη : Tendsto η atTop (𝓝 0)) (hpos : ∀ m, 0 < η m)
    (hu : ∀ m, ToneLaw (N m) (C m) (η m) (u m))
    (e : ι) (he : A e = 1) (j i : Fin d.p) (l : P.L) (a : ι)
    (ha : P.rep l a ≠ P.rep l e) :
    Tendsto (fun m => ∫ x, (G m).meanGram (u m) j i 1 (A a m)⁻¹ 1 (P.w l m) x)
      atTop (𝓝 0) :=
  (P.separated_miss hN hA e he l a ha).meanGram
    uniformD.one (hA a).inv unmasked_slow (P.slow l) hG hC hη hpos hu j i

end Masks
end Peak
