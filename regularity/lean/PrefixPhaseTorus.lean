import PrefixPhaseField
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!
# Translation-invariant integration of periodic lifts

The lattice and its half-open fundamental domain are built from a real
basis. Only the integrand needs to be periodic; a lift of the phase itself
may change by integral multiples of the period.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Set Metric Filter Smooth Evaluation
open scoped Topology ContDiff Pointwise

variable {ι Y : Type} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev Frame (ι : Type) [Fintype ι] := Module.Basis ι ℝ (Space ι)
abbrev Lattice (b : Frame ι) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
abbrev tile (b : Frame ι) := ZSpan.fundamentalDomain b

def Periodic (b : Frame ι) {Y : Type} (f : Space ι → Y) :=
  ∀ v : Lattice b, ∀ x, f (v.val + x) = f x

variable {b : Frame ι} {f : Space ι → Y}

omit [NormedSpace ℝ Y] in
lemma Periodic.bound (h : Periodic b f) (hf : Continuous f) :
    ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨v,hv,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  rw [← h v x]
  exact hC _ (subset_closure hv)

lemma Periodic.fd (h : Periodic b f) (hf : ContDiff ℝ ∞ f) : Periodic b (fderiv ℝ f) := by
  intro v x
  have ha : HasFDerivAt (fun y => v.val + y) (ContinuousLinearMap.id ℝ (Space ι)) x :=
    (hasFDerivAt_id x).const_add _
  have he := (hf.differentiable (by simp) (v.val+x)).hasFDerivAt.comp
    (f:=fun y => v.val + y) x ha
  rw [ContinuousLinearMap.comp_id,show f ∘ (fun y => v.val + y) = f from funext (h v)] at he
  exact he.fderiv.symm

lemma Periodic.dir (h : Periodic b f) (hf : ContDiff ℝ ∞ f) (v : Space ι) :
    Periodic b (fun x => fderiv ℝ f x v) := fun w x => congrArg (fun T => T v) (h.fd hf w x)

variable (μ : Measure (Space ι)) [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ Y] in
lemma on_tile (b : Frame ι) (hf : Continuous f) : IntegrableOn f (tile b) μ :=
  (hf.continuousOn.integrableOn_compact (ZSpan.fundamentalDomain_isBounded b).isCompact_closure).mono_set
    subset_closure

lemma Periodic.translate (h : Periodic b f) (v : Space ι) :
    (∫ x in tile b, f (v+x) ∂μ) = ∫ x in tile b, f x ∂μ := by
  have : Countable (Lattice b) := countable_of_Lindelof_of_discrete
  have H := ZSpan.isAddFundamentalDomain' b μ
  have he := (measurePreserving_vadd v μ).setIntegral_image_emb (measurableEmbedding_const_vadd v) f (tile b)
  apply he.symm.trans
  exact (H.vadd_of_comm v).setIntegral_eq H h

lemma derivative_zero (hf : ContDiff ℝ ∞ f) (h : Periodic b f) (v : Space ι) :
    (∫ x in tile b, fderiv ℝ f x v ∂μ) = 0 := by
  let F := fun (t : ℝ) x => f (t • v + x)
  let G := fun (t : ℝ) x => fderiv ℝ f (t • v + x) v
  have hd : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C,hC⟩ := (h.dir hf v).bound hd
  have h₁ (t : ℝ) : Continuous (F t) := hf.continuous.comp (by fun_prop)
  have h₂ (t : ℝ) : Continuous (G t) := hd.comp (by fun_prop)
  have h₃ (x : Space ι) (t : ℝ) : HasDerivAt (fun u => F u x) (G t x) t := by
    have ht : HasDerivAt (fun u : ℝ => u • v + x) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).add_const x
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ ht
  have : IsFiniteMeasure (μ.restrict (tile b)) := isFiniteMeasure_restrict.mpr
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ.restrict (tile b)) (F:=F) (F':=G) (bound:=fun _ => C) (s:=univ) (x₀:=0) univ_mem
    (Eventually.of_forall fun t => (on_tile μ b (h₁ t)).1) (on_tile μ b (h₁ 0))
    (on_tile μ b (h₂ 0)).1 (Eventually.of_forall fun _ _ _ => hC _)
    (integrable_const C) (Eventually.of_forall fun x t _ => h₃ x t)
  have e : (fun t => ∫ x in tile b, F t x ∂μ) = fun _ => ∫ x in tile b, f x ∂μ :=
    funext fun t => h.translate μ (t • v)
  have hx := hi.2
  rw [e] at hx
  have he := hx.unique (hasDerivAt_const _ _)
  simpa [G] using he

end HaefligerThurston.Prefix.Phase
