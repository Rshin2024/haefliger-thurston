import FiniteDirect.TransportHomology
import FiniteCritical.ComponentFamily

/-!
# Spatial jets of a locally finite-order simplex family

Taking a spatial derivative of an ambient extension amounts to
precomposing its total derivative with the fixed spatial inclusion.
This works on faces without differentiating an extension in an
unspecified transverse direction of the simplex.
-/
noncomputable section
namespace FiniteTransport
open scoped ContDiff Topology
open Filter Set

variable {k : ℕ} {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ}

/-- A two-variable function locally extends across the parameter simplex. -/
def LocalJoint (r : ℕ) (f : Δ k → X → Y) : Prop :=
  ∀ (t : Δ k) (x : X), ∃ V ∈ 𝓝 (t.val,x),
    ∃ G : Parameters k × X → Y,
      ContDiffOn ℝ r G V ∧ ∀ (s : Δ k) y, (s.val,y) ∈ V → G (s.val,y) = f s y

variable {f : Δ k → X → Y}

theorem LocalJoint.regular (h : LocalJoint r f) (t : Δ k) : ContDiff ℝ r (f t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨V,hV,G,hG,e⟩ := h t x
  have eq : (fun y => G (t.val,y)) =ᶠ[𝓝 x] f t := by
    have hc : Continuous (fun y : X => (t.val,y)) := continuous_const.prodMk continuous_id
    filter_upwards [(hc.tendsto x).eventually (show ∀ᶠ z in 𝓝 (t.val,x), z ∈ V from hV)]
      with y hy using e t y hy
  exact ((hG.contDiffAt hV).comp x (f := fun y => (t.val,y))
    (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq eq.symm

theorem LocalJoint.value (h : LocalJoint r f) : Continuous (Function.uncurry f) := by
  let F := fun p : Δ k × X => (p.1.val,p.2)
  have hc : Continuous F := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  obtain ⟨V,hV,G,hG,e⟩ := h t x
  have eq : Function.uncurry f =ᶠ[𝓝 (t,x)] G ∘ F := by
    filter_upwards [(hc.tendsto (t,x)).eventually (show ∀ᶠ p in 𝓝 (F (t,x)), p ∈ V from hV)]
      with y hy using (e y.1 y.2 hy).symm
  exact ((hG.contDiffAt hV).continuousAt.comp (f := F) hc.continuousAt).congr eq.symm

theorem LocalJoint.derivative (h : LocalJoint (r+1) f) :
    LocalJoint r (fun t => fderiv ℝ (f t)) := by
  intro t x
  obtain ⟨V,hV,G,hG,e⟩ := h t x
  obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp hV
  let B := ContinuousLinearMap.inr ℝ (Parameters k) X
  have hw := hG.mono hW
  have hd : ContDiffOn ℝ r (fderiv ℝ G) W :=
    hw.fderiv_of_isOpen ho (by simp)
  refine ⟨W, ho.mem_nhds hx, fun z => (fderiv ℝ G z).comp B,
    hd.clm_comp contDiffOn_const, ?_⟩
  intro s y hy
  have he : (fun w => G (s.val,w)) =ᶠ[𝓝 y] f s := by
    have hc : Continuous (fun w : X => (s.val,w)) := continuous_const.prodMk continuous_id
    filter_upwards [(hc.tendsto y).eventually (ho.eventually_mem hy)] with w h' using
      e s w (hW h')
  have hd' := (hw.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  change (fderiv ℝ G (s.val,y)).comp B = fderiv ℝ (f s) y
  rw [← he.fderiv_eq]
  exact (hd'.hasFDerivAt.comp y (f := fun w => (s.val,w))
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) s.val y)).fderiv.symm

theorem LocalJoint.joint (h : LocalJoint r f) (i : ℕ) (hi : i ≤ r) :
    Critical.Component.Joint f i := by
  induction i generalizing r Y with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ X Y).symm.continuous.comp h.value
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r =>
      have h' := ih h.derivative (Nat.le_of_succ_le_succ hi)
      unfold Critical.Component.Joint
      simp_rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      exact (continuousMultilinearCurryRightEquiv' ℝ i X Y).symm.continuous.comp h'

theorem LocalJoint.jets (h : LocalJoint r f) : Critical.Component.Jets r f :=
  ⟨h.regular, h.joint⟩

end FiniteTransport
