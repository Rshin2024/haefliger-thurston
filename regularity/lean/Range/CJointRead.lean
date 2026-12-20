import Range.CJoint
import Range.CSmallAffine

/-! The joint subobject is preserved under arbitrary affine subdivision and rebasing. -/

noncomputable section
namespace HTRange
open FiniteOrderTools FiniteTransport
open AffinePlot (bary interpolate)
open Critical.Component (origin)
open FiniteDirect (order)

/-- A barycentric read has the joint extension obtained by precomposition with
the ambient linear interpolation. The constant right factor is absorbed by
taking the transport from the image of vertex zero. -/
theorem joint_read {n i j : ℕ} [FiniteDirect.Regularity]
    {x : XObj n order Set.univ j} (hx : Joint x.val.val)
    (v : Strip.V i → AffinePlot.Point j) :
    Joint (((affineX n order Set.univ).read v x).val.val) := by
  have h := (hx.valid x.val.regular).joint (bary v (origin i))
  let P (q : Parameters i × E n) := (interpolate v q.1, q.2)
  have hp : ContDiff ℝ order P :=
    ((interpolate v).contDiff.comp contDiff_fst).prodMk contDiff_snd
  intro t z
  obtain ⟨V,hV,G,hG,e⟩ := h (bary v t) z
  exact ⟨P ⁻¹' V, hp.continuous.continuousAt.preimage_mem_nhds hV,
    G ∘ P, hG.comp hp.contDiffOn (Set.mapsTo_preimage _ _), fun s y hy => e (bary v s) y hy⟩

theorem jointPart_read {n i j : ℕ} [FiniteDirect.Regularity]
    {x : (strip (X n order Set.univ)).simplex j} (hx : (jointPart n).mem x)
    (v : Strip.V i → AffinePlot.Point j) :
    (jointPart n).mem ((affineX n order Set.univ).read v x) :=
  joint_read (x := x) hx v

end HTRange
