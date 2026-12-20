import Range.GBase
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Inversion on an open injectivity domain -/
noncomputable section
namespace HTRange

open FiniteTransport Filter Set
open scoped ContDiff Topology

variable {n r : ℕ} {U : Set (E n)}

private theorem inverse_at (f : E n → E n) (hf : ContDiff ℝ r f) (hr : 1 ≤ r)
    (hU : IsOpen U) (hi : Set.InjOn f U) {x : E n} (hx : x ∈ U)
    (hu : IsUnit (fderiv ℝ f x)) :
    f '' U ∈ 𝓝 (f x) ∧ ContDiffAt ℝ r (Function.invFunOn f U) (f x) := by
  have hr' : (r : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  obtain ⟨L,hL⟩ := hu
  have hd : HasFDerivAt f
      (ContinuousLinearEquiv.ofUnit L : E n →L[ℝ] E n) x := by
    change HasFDerivAt f L.val x
    rw [hL]
    exact (hf.differentiable hr' x).hasFDerivAt
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hd hr'
  have he : x ∈ e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd hr'
  have hm : Filter.map f (𝓝 x) = 𝓝 (f x) := e.map_nhds_eq he
  have hback : ContDiffAt ℝ r (e.symm : E n → E n) (f x) :=
    hf.contDiffAt.to_localInverse hd hr'
  have heq : Function.invFunOn f U =ᶠ[𝓝 (f x)] e.symm := by
    rw [← hm, Filter.EventuallyEq, eventually_map]
    filter_upwards [hU.mem_nhds hx,e.open_source.mem_nhds he] with a ha he'
    exact (hi.leftInvOn_invFunOn ha).trans (e.left_inv he').symm
  refine ⟨?_, hback.congr_of_eventuallyEq heq⟩
  rw [← hm]
  exact image_mem_map (hU.mem_nhds hx)

/-- The inverse need only be regular on the image of the chosen open domain. -/
theorem inverse_on (f : E n → E n) (hf : ContDiff ℝ r f) (hr : 1 ≤ r)
    {U : Set (E n)} (hU : IsOpen U) (hi : Set.InjOn f U)
    (hu : ∀ x ∈ U, IsUnit (fderiv ℝ f x)) :
    IsOpen (f '' U) ∧ ∃ G, ContDiffOn ℝ r G (f '' U) ∧ ∀ x ∈ U, G (f x) = x := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, Function.invFunOn f U, ?_, fun _ hx =>
    hi.leftInvOn_invFunOn hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (inverse_at f hf hr hU hi hx (hu x hx)).1
  · rintro _ ⟨x,hx,rfl⟩
    exact (inverse_at f hf hr hU hi hx (hu x hx)).2.contDiffWithinAt

end HTRange
