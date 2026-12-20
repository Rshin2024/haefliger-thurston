import FiniteDirect.Order
import FiniteDirect.FrameData
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Ring.Units

/-! Local Cʳ coordinates give arrows of the finite germ groupoid for every r ≥ 1. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

namespace Front

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDirect.Regularity] in
lemma unit_of_injective [FiniteDimensional ℝ E] (L : E →L[ℝ] E)
    (h : Function.Injective L) : IsUnit L := by
  have b : Function.Bijective L.toLinearMap :=
    ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  let e := (LinearEquiv.ofBijective L.toLinearMap b).toContinuousLinearEquiv
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ E).symm e, rfl⟩

variable [CompleteSpace E]

lemma chart_of_unit {f : E → E} {x : E}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ FiniteDirect.order f y)
    (u : IsUnit (fderiv ℝ f x)) :
    ∃ c : Chart E, x ∈ c.map.source ∧ (c.map : E → E) = f := by
  have d := h.self_of_nhds
  have ce : ContinuousAt (fderiv ℝ f) x := d.continuousAt_fderiv (by simp)
  have ne : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ FiniteDirect.order f y ∧ IsUnit (fderiv ℝ f y) :=
    h.and (ce.eventually (Units.isOpen.eventually_mem u))
  obtain ⟨V,hV,vo,hx⟩ := mem_nhds_iff.mp ne
  obtain ⟨a,ha⟩ := u
  have hd : HasFDerivAt f ((ContinuousLinearEquiv.ofUnit a) : E →L[ℝ] E) x := by
    change HasFDerivAt f a.val x
    rw [ha]
    exact (d.differentiableAt (by simp)).hasFDerivAt
  let f₀ := d.toOpenPartialHomeomorph f hd (by simp)
  let e := f₀.restrOpen V vo
  have he : (e : E → E) = f := rfl
  have hx' : x ∈ e.source := ⟨d.mem_toOpenPartialHomeomorph_source hd (by simp),hx⟩
  have hs (z : E) (hz : z ∈ e.source) :
      ContDiffAt ℝ FiniteDirect.order e z ∧ IsUnit (fderiv ℝ e z) := hV hz.2
  refine ⟨⟨e,fun z hz => (hs z hz).1.contDiffWithinAt,?_⟩,hx',he⟩
  intro y hy
  obtain ⟨hy',hy''⟩ := hs (e.symm y) (e.map_target hy)
  obtain ⟨b,hb⟩ := hy''
  have hdy : HasFDerivAt e ((ContinuousLinearEquiv.ofUnit b) : E →L[ℝ] E) (e.symm y) := by
    change HasFDerivAt e b.val _
    rw [hb]
    exact (hy'.differentiableAt (by simp)).hasFDerivAt
  exact (e.contDiffAt_symm hy hdy hy').contDiffWithinAt

end Front
end FiniteOrderTools.FiniteGerms
