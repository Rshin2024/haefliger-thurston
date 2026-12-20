import Range.SReadLabel
import Range.SPoint
import Range.CSize
import Range.AContract
import FiniteDirect.AffinePlotTight

/-! Uniform control of marked affine readings and their simultaneous placement. -/
noncomputable section
namespace HTRange.S
open FiniteTransport FiniteOrderTools
open FiniteOrderTools.AffinePlot (bary)

variable {n r p k B : ℕ} {M : Marks} {C δ : ℝ}

/-- A simplex of vertex diameter at most δ reads entirely inside that diameter
from the new base vertex. The common support ball is unchanged. -/
theorem affine_sizeY (v : Fin (k+1) → Δ p)
    (hd : ∀ i j, dist (v i).val (v j).val ≤ δ)
    {q : YObj n r M Set.univ p} (hq : Good C q) :
    SizeY (|C| * δ) ((affineY n r M Set.univ).read v q) :=
  (hq.mono (le_abs_self C)).reparam (abs_nonneg C) (bary v) (Box.affineContinuous v)
    (δ := δ) (fun s => AffinePlot.Stairs.bary_close s (Critical.Component.origin k) hd)

/-- This bound is independent of the address, its depth and the number of
vertices in the tuple. Only the denominator depends on the depth. -/
theorem size_readAt (hB : 2 ≤ B) {a : Addr p} (ha : Legal B a)
    (V : Fin (k+1) → Addr p) (hv : ∀ i j, (V i).2 j ≤ B)
    (hj : ∀ i, Legal B (join B a (V i)))
    {q : YObj n r M Set.univ p} (hq : Good C q) :
    SizeY (|C| * (((p : ℝ)+1) * (B : ℝ)) / (B : ℝ)^a.1) (readAt B V q a) := by
  rw [mul_div_assoc]
  exact affine_sizeY (fun i => point B (join B a (V i)))
    (fun i j => point_diam hB ha (hj i) (hj j) (hv i) (hv j)) hq

/-- Apply simultaneous placement to any legal subfamily of a bounded shape. -/
theorem place_read (sim : Simultaneous n r p B) (g : Grid p n (r-1) B)
    (hg : g.Good) (hB : 2 ≤ B) (A : Set (Addr p)) (ha : ∀ a ∈ A, Legal B a)
    (V : Fin (k+1) → Addr p) (hv : ∀ i j, (V i).2 j ≤ B)
    (hj : ∀ a ∈ A, ∀ i, Legal B (join B a (V i)))
    (q : YObj n r M Set.univ p) (hq : Good C q) :
    ∃ u : YObj n r M (g.K A) k, g.Places A (fun a => readAt B V q a.val) u := by
  refine sim g A ha (hg.compact A ha) ?_ (fun a => readAt B V q a.val)
    (|C| * (((p : ℝ)+1) * (B : ℝ))) ?_
  · intro a b hab
    exact hg.sep (ha _ a.property) (ha _ b.property) (fun h => hab (Subtype.ext h))
  · intro a
    exact size_readAt hB (ha _ a.property) V hv (hj _ a.property) hq

/-- Specialization to all slots of a canonical shape. -/
theorem place_shape (sim : Simultaneous n r p B) (g : Grid p n (r-1) B)
    (hg : g.Good) (hB : 2 ≤ B) (s : Shape p B)
    (q : YObj n r M Set.univ p) (hq : Good C q) :
    ∃ u : YObj n r M (g.K s.slots) s.dim,
      g.Places s.slots (fun a => readAt B s.V q a.val) u :=
  place_read sim g hg hB s.slots (fun _ ha => ha.1) s.V s.offset
    (fun _ ha => ha.2) q hq

end HTRange.S
