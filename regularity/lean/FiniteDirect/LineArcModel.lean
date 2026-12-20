import FiniteDirect.Order
import FiniteDirect.LineArcStep

/-! Scalar coordinates for Cʳ germs on the one-dimensional Euclidean model. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.LineArc
open scoped ContDiff Topology
open Set Filter

abbrev L := Model 1

def coord : L ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

def scalar (f : L → L) (t : ℝ) := coord (f (coord.symm t))

def lift (f : ℝ → ℝ) (x : L) := coord.symm (f (coord x))

omit [FiniteDirect.Regularity] in
lemma lift_scalar (f : L → L) : lift (scalar f) = f := by
  funext x
  simp only [lift,scalar,coord.symm_apply_apply]

omit [FiniteDirect.Regularity] in
lemma lift_id : lift id = id := by
  funext x
  exact coord.symm_apply_apply x

omit [FiniteDirect.Regularity] in
lemma lift_neg : lift (-id) = (-id) := by
  funext x
  change coord.symm (-(coord x)) = -x
  rw [map_neg,coord.symm_apply_apply]

lemma scalar_regular (f : Chart L) (x : L) (h : x ∈ f.map.source) :
    Regular (scalar f.map) (coord x) := by
  have hf : ∀ᶠ y in 𝓝 (coord x), ContDiffAt ℝ FiniteDirect.order (scalar f.map) y := by
    have he : coord.symm (coord x) ∈ f.map.source := by rwa [coord.symm_apply_apply]
    filter_upwards [coord.symm.continuous.continuousAt.eventually
      (f.map.open_source.eventually_mem he)] with y hy
    exact coord.contDiff.contDiffAt.comp y ((f.smooth.contDiffAt
      (f.map.open_source.mem_nhds hy)).comp y coord.symm.contDiff.contDiffAt)
  refine ⟨hf,?_⟩
  let a := germ f x h
  have h1 : HasDerivAt coord.symm (coord.symm 1) (coord x) :=
    coord.symm.toContinuousLinearMap.hasDerivAt
  have hd : HasFDerivAt f.map (derivative a).val (coord.symm (coord x)) := by
    rw [coord.symm_apply_apply]
    exact ((f.smooth.contDiffAt (f.map.open_source.mem_nhds h)).differentiableAt
      (by simp)).hasFDerivAt
  have hs : HasDerivAt (scalar f.map) (coord ((derivative a).val (coord.symm 1))) (coord x) :=
    coord.hasFDerivAt.comp_hasDerivAt _ (hd.comp_hasDerivAt _ h1)
  have hv : Function.Injective (derivative a).val :=
    (ContinuousLinearEquiv.ofUnit (derivative a)).injective
  rw [hs.deriv]
  intro e
  have h0 := coord.injective (e.trans (map_zero coord).symm)
  have h2 := hv (h0.trans (map_zero (derivative a).val).symm)
  exact one_ne_zero (coord.symm.injective (h2.trans (map_zero coord.symm).symm))

variable {f g : ℝ → ℝ} {t : ℝ}

omit [FiniteDirect.Regularity] in
lemma lift_eq (he : f =ᶠ[𝓝 t] g) :
    lift f =ᶠ[𝓝 (coord.symm t)] lift g := by
  have h : Tendsto coord (𝓝 (coord.symm t)) (𝓝 t) := by
    simpa only [coord.apply_symm_apply] using coord.continuous.tendsto (coord.symm t)
  exact (h.eventually he).mono fun _ e => congrArg coord.symm e

lemma lift_chart (h : Regular f t) :
    ∃ c : Chart L, coord.symm t ∈ c.map.source ∧ (c.map : L → L) = lift f := by
  have hs : Tendsto coord (𝓝 (coord.symm t)) (𝓝 t) := by
    simpa only [coord.apply_symm_apply] using coord.continuous.tendsto (coord.symm t)
  apply Front.chart_of_unit
  · filter_upwards [hs.eventually h.smooth] with x hx
    exact coord.symm.contDiff.contDiffAt.comp x (hx.comp x coord.contDiff.contDiffAt)
  have hd : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (deriv f t))
      (coord (coord.symm t)) := by
    rw [coord.apply_symm_apply]
    exact ((h.smooth.self_of_nhds.differentiableAt (by simp)).hasDerivAt).hasFDerivAt
  have he := coord.symm.hasFDerivAt.comp (coord.symm t)
    (hd.comp (coord.symm t) coord.hasFDerivAt)
  apply Front.unit_of_injective
  change Function.Injective (fderiv ℝ (coord.symm ∘ f ∘ coord) (coord.symm t))
  rw [he.fderiv]
  intro u v huv
  change coord.symm (coord u * deriv f t) = coord.symm (coord v * deriv f t) at huv
  exact coord.injective (mul_right_cancel₀ h.nz (coord.symm.injective huv))

def chart (f : ℝ → ℝ) (t : ℝ) (h : Regular f t) := (lift_chart h).choose

def arrow (f : ℝ → ℝ) (t : ℝ) (h : Regular f t) : Arrow L :=
  germ (chart f t h) (coord.symm t) (lift_chart h).choose_spec.1

lemma arrow_eq {c : Chart L} {x : L} {hx : x ∈ c.map.source} (h : Regular f t)
    (ex : coord.symm t = x) (e : lift f =ᶠ[𝓝 (coord.symm t)] c.map) :
    arrow f t h = germ c x hx := by
  apply germ_eq.mpr
  exact ⟨ex,((lift_chart h).choose_spec.2.eventuallyEq).trans e⟩

lemma arrow_same (hf : Regular f t) (hg : Regular g t) (e : f =ᶠ[𝓝 t] g) :
    arrow f t hf = arrow g t hg :=
  arrow_eq hf rfl ((lift_eq e).trans (lift_chart hg).choose_spec.2.symm.eventuallyEq)

end FiniteOrderTools.FiniteGerms.LineArc
