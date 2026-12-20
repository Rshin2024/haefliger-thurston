import Pair.VLaws
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # A simultaneous limit of all readings on the selected fiber -/

namespace HTPair.V
open MeasureTheory Filter Metric
open scoped Topology

variable {G J Y Z : Type} [Group G] [MeasurableSpace Y] [MeasurableSpace Z]
    {s : HTOrbit.V.Space G} {ν : Measure Y} {σ : Measure Z}

/-- The low readings control the finite sums of squares. The full readings have
the same coordinate limits and carry all the linear identities and inequalities. -/
theorem limit_selected (f : Fiber s ν σ) (K : J → s.X → G → ℝ)
    (C : Set (Y × Z)) (y : Y) (H L : ℕ → J → G → ℝ)
    (hlin : ∀ m, Linear f K C y (H m))
    (hv : ∀ j u, Tendsto (fun m => H m j u - L m j u) atTop (𝓝 0))
    (hb : ∀ j, ∃ c : ℝ, ∀ m, ∀ D : Finset G,
      (∀ a ∈ D, ∀ b ∈ D, f.tie y a b → a = b) → (∑ a ∈ D, (L m j a)^2) ≤ c) :
    ∃ W, Selected f K C y W := by
  classical
  let p : Ultrafilter ℕ := Ultrafilter.of atTop
  have hp : p.toFilter ≤ atTop := Ultrafilter.of_le _
  have hlim (j : J) (u : G) : ∃ w : ℝ,
      Tendsto (fun m => L m j u) p.toFilter (𝓝 w) := by
    obtain ⟨c, hc⟩ := hb j
    have hm : closedBall (0 : ℝ) (Real.sqrt c) ∈ p.map (fun m => L m j u) := by
      rw [Ultrafilter.mem_map]
      change ∀ᶠ m in p.toFilter, L m j u ∈ closedBall (0 : ℝ) (Real.sqrt c)
      refine Eventually.of_forall fun m => mem_closedBall_zero_iff.mpr ?_
      apply Real.le_sqrt_of_sq_le
      rw [Real.norm_eq_abs, sq_abs]
      simpa only [Finset.sum_singleton] using hc m {u} (by simp)
    obtain ⟨w, _, hw⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
    exact ⟨w, hw⟩
  choose W hL using hlim
  have hH (j : J) (u : G) : Tendsto (fun m => H m j u) p.toFilter (𝓝 (W j u)) := by
    simpa only [sub_add_cancel, zero_add] using
      ((hv j u).mono_left hp).add (hL j u)
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨c, hc⟩ := hb j
    refine ⟨c, ?_⟩
    intro D hD
    apply le_of_tendsto' (tendsto_finsetSum D (f := fun a m => (L m j a)^2)
      (fun a _ => (hL j a).pow 2))
    exact fun m => hc m D hD
  · intro j u h
    apply tendsto_nhds_unique_of_eventuallyEq (hH j u) tendsto_const_nhds
    exact Eventually.of_forall fun m => (hlin m).zero j u h
  · intro j u k v h
    apply tendsto_nhds_unique_of_eventuallyEq (hH j u) (hH k v)
    exact Eventually.of_forall fun m => (hlin m).eq j u k v h
  · intro j u k v l a h
    apply tendsto_nhds_unique_of_eventuallyEq (hH j u) ((hH k v).add (hH l a))
    exact Eventually.of_forall fun m => (hlin m).add j u k v l a h
  · intro j c hc h₁ h₂
    exact ge_of_tendsto' (hH j 1) fun m => (hlin m).hit j c hc h₁ h₂

end HTPair.V
