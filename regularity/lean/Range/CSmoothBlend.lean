import Range.CData
import FiniteDirect.TransportBased
import FiniteDirect.FoldGraph

/-! Joint regularity of affine interpolation and of the interpolation prism. -/

noncomputable section
namespace HTRange.C

open FiniteTransport FiniteDirect
open FiniteTransport.Box.Fold (Mark clock bit)
open scoped Topology ContDiff

variable [Regularity] {n k m : ℕ} {x : XObj n order Set.univ k}

/-- The interpolation at the vertices has a global extension in the
simplex parameters. Only spatial regularity of the input is used. -/
private theorem vertex_sum_regular (x : XObj n order Set.univ k) :
    ContDiff ℝ order (fun z : Parameters k × E n =>
      ∑ i : Fin (k+1), z.1 i • x.val.val (stdSimplex.vertex i) z.2) := by
  apply ContDiff.sum
  intro i _
  exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst).smul
    ((x.val.regular.jets.regular (stdSimplex.vertex i)).comp contDiff_snd)

theorem affine_joint (hx : AffinePlot x) : Joint x.val.val :=
  Joint.of_global _ (vertex_sum_regular x) (fun t y => (hx t y).symm)

/-- Pull a jointly regular input back by the affine map of a marked
simplex, interpolate using its clock, and precompose by one fixed map. -/
theorem prism_formula_joint (hj : Joint x.val.val) (v : Mark m k)
    (u : E n → E n) (hu : ContDiff ℝ order u) :
    LocalJoint order (fun (t : Δ m) (y : E n) =>
      (1 - (clock v t : ℝ)) • x.val.val (stdSimplex.map (Prod.fst ∘ v) t) (u y)
      + (clock v t : ℝ) • ∑ i : Fin (k+1),
        (stdSimplex.map (Prod.fst ∘ v) t).val i • x.val.val (stdSimplex.vertex i) (u y)) := by
  intro t y
  let L : Parameters m →L[ℝ] Parameters k :=
    (FunOnFinite.linearMap ℝ ℝ (Prod.fst ∘ v)).toContinuousLinearMap
  let P := fun z : Parameters m × E n => (L z.1, u z.2)
  have hP : ContDiff ℝ order P :=
    (L.contDiff.comp contDiff_fst).prodMk (hu.comp contDiff_snd)
  let a := fun z : Parameters m × E n => FunOnFinite.linearMap ℝ ℝ (bit v) z.1 0
  have ha : ContDiff ℝ order a :=
    (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp
      ((FunOnFinite.linearMap ℝ ℝ (bit v)).toContinuousLinearMap.contDiff.comp contDiff_fst)
  obtain ⟨V,hV,G,hG,e⟩ := hj (stdSimplex.map (Prod.fst ∘ v) t) (u y)
  refine ⟨P ⁻¹' V,hP.continuous.continuousAt.preimage_mem_nhds hV,?_,?_,?_⟩
  · exact fun z => (1 - a z) • G (P z) + a z •
      ∑ i : Fin (k+1), (P z).1 i • x.val.val (stdSimplex.vertex i) (P z).2
  · exact ((contDiff_const.sub ha).contDiffOn.smul
      (hG.comp hP.contDiffOn (fun _ hz => hz))).add
        (ha.contDiffOn.smul ((vertex_sum_regular x).comp hP).contDiffOn)
  · intro s z hz
    exact congrArg (fun w : E n => (1 - a (s.val,z)) • w + a (s.val,z) •
      ∑ i : Fin (k+1), (P (s.val,z)).1 i • x.val.val (stdSimplex.vertex i) (u z))
        (e (stdSimplex.map (Prod.fst ∘ v) s) (u z) hz)

end HTRange.C
