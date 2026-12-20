import Range.GBase
import Range.LCut
import Range.LSmall

/-! # Correcting one fixed inverse near its parameter

Cut off the spatial displacement in the neighborhood where the reference
inverse is exact. A parameter-only cutoff restricts its use to the small
jet range, so the correction can be inverted as a global family.
-/

noncomputable section
namespace HTRange.Local

open FiniteTransport Critical.Component FiniteOrderTools.Rapid Metric Set Filter
open scoped Topology

variable {T : Type} [MetricSpace T] {n r : ℕ} {K : Set (E n)}

private theorem tent (a : T) {d : ℝ} (hd : 0 < d) :
    ∃ β : T → ℝ, Continuous β ∧ (∀ t, β t ∈ Icc 0 1) ∧
      (∀ t, dist t a < d/2 → β t = 1) ∧ ∀ t, d ≤ dist t a → β t = 0 := by
  let β := fun t => min (d/2) (max 0 (d - dist t a)) / (d/2)
  have h : 0 < d / 2 := half_pos hd
  refine ⟨β,?_,?_,?_,?_⟩
  · exact (continuous_const.min (continuous_const.max
      (continuous_const.sub (continuous_id.dist continuous_const)))).div_const _
  · intro t
    exact ⟨div_nonneg (le_min h.le (le_max_left _ _)) h.le,
      (div_le_one h).mpr (min_le_left _ _)⟩
  · intro t ht
    unfold β
    rw [min_eq_left (le_max_of_le_right (by linarith : d/2 ≤ d - dist t a)),
      div_self h.ne']
  · intro t ht
    unfold β
    rw [max_eq_left (sub_nonpos.mpr ht), min_eq_right h.le, zero_div]

/-- A family of global jet maps agreeing with the left inverse on a product
of open neighborhoods in parameter and source. -/
theorem anchor_left [CompactSpace T] (F : ChartOn r T K) (hr : 1 ≤ r) (hK : IsCompact K)
    (a : T) {G : E n → E n} {U : Set (E n)}
    (hG : ContDiff ℝ r G) (ho : IsOpen U) (hk : K ⊆ U)
    (hg : ∀ x ∈ U, G (F.f a x) = x) :
    ∃ (H : T → E n → E n) (V : Set (E n)) (δ : ℝ),
      Jets r H ∧ IsOpen V ∧ K ⊆ V ∧ 0 < δ ∧
        ∀ t, dist t a < δ → ∀ x ∈ V, H t (F.f t x) = x := by
  obtain ⟨D,χ,hd,hsub,hχ,h1,h0⟩ := cutoff hK ho hk
  let u := fun t x => χ x • (G (F.f t x) - x)
  have hu : Jets r u :=
    mul_jets (((Jets.const hG).comp F.jets).sub (Jets.const contDiff_id)) hχ
  have off (t : T) (x : E n) (hx : x ∉ D) : u t x = 0 := by
    rw [show u t x = χ x • (G (F.f t x) - x) from rfl, h0 x hx, zero_smul]
  have at_a (x : E n) : u a x = 0 := by
    by_cases h : x ∈ D
    · unfold u
      rw [hg x (hsub h), sub_self, smul_zero]
    exact off a x h
  obtain ⟨d,hd',hsmall⟩ := uniform_jets hu hd off
  obtain ⟨β,hβ,hrange,hon,hout⟩ := tent a hd'
  let w := fun t => β t • u t
  have hw : Jets r w := hu.smul hβ
  have woff (t : T) (x : E n) (hx : x ∉ D) : w t x = 0 := by
    unfold w
    rw [Pi.smul_apply,off t x hx,smul_zero]
  have size (t : T) : Size (w t) r (1/2) := by
    rcases lt_or_ge (dist t a) d with h|h
    · exact Critical.Calculus.size_mono
        (scaled_size (hu.regular t) (hsmall t a h at_a) (β t) (hrange t).1) le_rfl
        (mul_le_of_le_one_left (by norm_num) (hrange t).2)
    · have hz : w t = 0 := by unfold w; rw [hout t h,zero_smul]
      intro x j hj
      have e : w t =ᶠ[𝓝 x] 0 := Filter.EventuallyEq.of_eq hz
      exact (vanished e r j hj).trans (by norm_num)
  obtain ⟨Q,hQ,hq⟩ := realize_small hr hw hd woff size
  let V := interior {x | χ x = 1}
  refine ⟨fun t => (Q t).symm ∘ G, V, d/2,
    hQ.inv_jets.comp (Jets.const hG), isOpen_interior, ?_, half_pos hd', ?_⟩
  · exact fun x hx => mem_interior_iff_mem_nhds.mpr (h1 x hx)
  intro t ht x hx
  have hχx : χ x = 1 := interior_subset (s := {y : E n | χ y = 1}) hx
  have he : Q t x = G (F.f t x) := by
    rw [hq]
    change x + β t • χ x • (G (F.f t x) - x) = _
    rw [hon t ht,hχx,one_smul,one_smul,add_sub_cancel]
  change (Q t).symm (G (F.f t x)) = x
  rw [← he,Equiv.symm_apply_apply]

end HTRange.Local
