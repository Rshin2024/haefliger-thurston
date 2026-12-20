import Range.MY
import FiniteDirect.FoldAffine

/-! Affine subdivision on supported plots, componentwise on marked plots. -/
noncomputable section
namespace HTRange
open FiniteTransport FiniteOrderTools Strip
open FiniteOrderTools.AffinePlot (bary corner bary_comp)
open Critical.Component (origin)

variable {n r j k m : ℕ} {U : Set (E n)} {M : Marks}

/-- The ratio does not see the change of base point. -/
theorem XObj.reparam_ratio (x : XObj n r U k) (f : Δ j → Δ k) (hf : Continuous f)
    (a b : Δ j) :
    (x.reparam f hf).val.val b * ((x.reparam f hf).val.val a)⁻¹ =
      x.val.val (f b) * (x.val.val (f a))⁻¹ := by
  simp only [XObj.reparam_val, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

private theorem affine_vertex (x : XObj n r U k) (u : V j → V k) :
    x.reparam (bary (corner ∘ u)) (Box.affineContinuous _) = x.pull u := by
  apply XObj.ext
  intro t
  exact congrArg₂ (fun a b : Δ k => x.val.val a * (x.val.val b)⁻¹)
    (Box.bary_vertex u t) (Box.bary_vertex u (origin j))

private theorem affine_comp (x : XObj n r U k)
    (u : V j → Δ k) (v : V m → Δ j) :
    (x.reparam (bary u) (Box.affineContinuous _)).reparam (bary v) (Box.affineContinuous _) =
      x.reparam (bary (fun i => bary u (v i))) (Box.affineContinuous _) := by
  apply XObj.ext
  intro t
  exact (x.reparam_ratio (bary u) (Box.affineContinuous u) (bary v (origin m)) (bary v t)).trans
    (congrArg₂ (fun a b : Δ k => x.val.val a * (x.val.val b)⁻¹)
      (bary_comp u v t) (bary_comp u v (origin m)))

def affineX (n r : ℕ) (U : Set (E n)) : Strip.Affine (strip (X n r U)) where
  read v x := XObj.reparam x (bary v) (Box.affineContinuous v)
  vertex v x := affine_vertex x v
  comp u v x := affine_comp x u v

def affineY (n r : ℕ) (M : Marks) (U : Set (E n)) :
    Strip.Affine (strip (Y n r M U)) where
  read v x := YObj.reparam x (bary v) (Box.affineContinuous v)
  vertex v x := YObj.ext (affine_vertex (YObj.base x) v)
    (fun i l => affine_vertex (YObj.entry x i l) v)
  comp u v x := YObj.ext (affine_comp (YObj.base x) u v)
    (fun i l => affine_comp (YObj.entry x i l) u v)

end HTRange
