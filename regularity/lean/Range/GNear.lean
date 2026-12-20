import Range.GBase
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units

/-! # A common embedding neighborhood for a compact family of spatial charts -/
noncomputable section
namespace HTRange.ChartOn
open FiniteTransport Critical.Component Filter Metric Set
open scoped Topology

variable {n r : ℕ} {T : Type} [TopologicalSpace T]
variable {S : Set T} {K : Set (E n)} {f : T → E n → E n}

/-- At a diagonal point normalize by the fixed inverse derivative.
The spatial derivative stays within 1/2 of the identity on one ball
for all nearby parameters. -/
private theorem diagonal (hf : Jets 1 f) {t : T} {x : E n}
    (hu : IsUnit (fderiv ℝ (f t) x)) :
    ∀ᶠ p : T × E n × E n in 𝓝 (t,x,x), f p.1 p.2.1 = f p.1 p.2.2 → p.2.1 = p.2.2 := by
  obtain ⟨e,he⟩ := hu
  let A : E n →L[ℝ] E n := (e⁻¹).val
  let B := fun p : T × E n =>
    A.comp (fderiv ℝ (f p.1) p.2) - ContinuousLinearMap.id ℝ (E n)
  have hc : Continuous B :=
    (continuous_const.clm_comp hf.derivative.value).sub continuous_const
  have h0 : B (t,x) = 0 := by
    change A.comp (fderiv ℝ (f t) x) - ContinuousLinearMap.id ℝ (E n) = 0
    rw [← he]
    exact sub_eq_zero.mpr e.inv_val
  have hb : ∀ᶠ p in 𝓝 (t,x), ‖B p‖ < 1/2 :=
    hc.norm.continuousAt.eventually (gt_mem_nhds (show ‖B (t,x)‖ < 1/2 by
      rw [h0,norm_zero]
      norm_num))
  obtain ⟨V,hV,W,hW,hvw⟩ := mem_nhds_prod_iff.mp hb
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hW
  have hnear := ball_mem_nhds x hδ
  refine mem_of_superset (prod_mem_nhds hV (prod_mem_nhds hnear hnear)) ?_
  rintro ⟨s,y,z⟩ ⟨hs,hy,hz⟩ h
  have hd : Differentiable ℝ (f s) := (hf.regular s).differentiable (by simp)
  have hbound (w : E n) (hw : w ∈ ball x δ) :
      ‖A.comp (fderiv ℝ (f s) w) - ContinuousLinearMap.id ℝ (E n)‖ ≤ 1/2 :=
    (show ‖B (s,w)‖ < 1/2 from hvw ⟨hs,hball hw⟩).le
  have hm := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := A ∘ f s) (fun w _ => (A.hasFDerivAt.comp w (hd w).hasFDerivAt).hasFDerivWithinAt)
    hbound hz hy
  change ‖A (f s y) - A (f s z) - (y-z)‖ ≤ 1/2 * ‖y-z‖ at hm
  change f s y = f s z at h
  rw [h,sub_self,zero_sub,norm_neg] at hm
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

/-- Thicken both the parameter set and the spatial set. The jets are global,
while injectivity and regularity need only hold on the initial compacta. -/
theorem nearOn (hf : Jets r f) (hr : 1 ≤ r) (hS : IsCompact S) (hK : IsCompact K)
    (hi : ∀ t ∈ S, Set.InjOn (f t) K)
    (hu : ∀ t ∈ S, ∀ x ∈ K, IsUnit (fderiv ℝ (f t) x)) :
    ∃ V : Set T, ∃ U : Set (E n), IsOpen V ∧ IsOpen U ∧ S ⊆ V ∧ K ⊆ U ∧
      (∀ t ∈ V, Set.InjOn (f t) U) ∧ ∀ t ∈ V, ∀ x ∈ U, IsUnit (fderiv ℝ (f t) x) := by
  let G := {p : T × E n × E n | IsUnit (fderiv ℝ (f p.1) p.2.1) ∧
    (f p.1 p.2.1 = f p.1 p.2.2 → p.2.1 = p.2.2)}
  have hl : Jets 1 f := hf.lower hr
  have c₁ : Continuous (fun p : T × E n × E n => f p.1 p.2.1) :=
    hl.value.comp (continuous_fst.prodMk continuous_snd.fst)
  have c₂ : Continuous (fun p : T × E n × E n => f p.1 p.2.2) :=
    hl.value.comp (continuous_fst.prodMk continuous_snd.snd)
  have cd : Continuous (fun p : T × E n × E n => fderiv ℝ (f p.1) p.2.1) :=
    hl.derivative.value.comp (continuous_fst.prodMk continuous_snd.fst)
  have hg : S ×ˢ (K ×ˢ K) ⊆ interior G := by
    rintro ⟨t,x,y⟩ ⟨ht,hx,hy⟩
    have u := hu t ht x hx
    apply mem_interior_iff_mem_nhds.mpr
    have hu' : ∀ᶠ p : T × E n × E n in 𝓝 (t,x,y),
        IsUnit (fderiv ℝ (f p.1) p.2.1) :=
      (cd.continuousAt (x := (t,x,y))).eventually (Units.isOpen.eventually_mem u)
    refine hu'.and ?_
    by_cases e : x = y
    · subst y
      exact diagonal hl u
    have ne : f t x ≠ f t y := fun h => e (hi t ht hx hy h)
    exact ((isOpen_ne_fun c₁ c₂).eventually_mem (x := (t,x,y)) ne).mono
      fun _ hn he => (hn he).elim
  obtain ⟨V,W,hV,hW,hs,hk,hsub⟩ :=
    generalized_tube_lemma hS (hK.prod hK) isOpen_interior hg
  obtain ⟨U₁,U₂,h₁,h₂,k₁,k₂,hpair⟩ := generalized_tube_lemma hK hK hW hk
  refine ⟨V,U₁ ∩ U₂,hV,h₁.inter h₂,hs,subset_inter k₁ k₂,?_,?_⟩
  · intro t ht x hx y hy h
    have g : (t,x,y) ∈ G := interior_subset (hsub ⟨ht,hpair ⟨hx.1,hy.2⟩⟩)
    exact g.2 h
  · intro t ht x hx
    have g : (t,x,x) ∈ G := interior_subset (hsub ⟨ht,hpair ⟨hx.1,hx.2⟩⟩)
    exact g.1

theorem near [CompactSpace T] (F : ChartOn r T K) (hr : 1 ≤ r) (hK : IsCompact K) :
    ∃ U : Set (E n), IsOpen U ∧ K ⊆ U ∧ (∀ t, Set.InjOn (F.f t) U) ∧
      ∀ t x, x ∈ U → IsUnit (fderiv ℝ (F.f t) x) := by
  obtain ⟨_,U,_,ho,hv,hk,hi,hu⟩ := nearOn F.jets hr isCompact_univ hK
    (fun t _ => F.inj t) (fun t _ => F.reg t)
  exact ⟨U,ho,hk,fun t => hi t (hv (mem_univ t)),fun t => hu t (hv (mem_univ t))⟩

end HTRange.ChartOn
