import FiniteDirect.Order
import FiniteDirect.FrameTransfer
import FiniteDirect.ReadCutSlide

/-!
# Continuous motion of the finite framed cover

Each moving value is read in a chosen anchored chart. On a neighborhood
it agrees with one fixed formula, including its derivatives along all
permitted parameters. This proves continuity without selecting a
continuous family of anchors.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front

variable {d : FramedCover n m X} {b : Buffer d} {x : X}
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {D : Registry b} {C : Param n m} {J : Inc n m}
variable {p q : Patch n m} {a c : IX m}

structure Motion (D : Registry b) where
  F : I × X → Param n m
  K : I × X → Inc n m
  cf : Continuous F
  ck : Continuous K
  admits : ∀ z, Admission D z.2 (F z) (K z)
  start : ∀ x, F (0,x) = central d x
  tangent : ∀ x, K (0,x) = vert n m

namespace Motion

variable (H : Motion D) {z : I × X}

def v (a : IX m) (z : I × X) := (D.patch z.2).read a (H.F z)
def edge (a c : IX m) (z : I × X) := (D.patch z.2).edge a c (H.F z)
def frame (a : IX m) (z : I × X) := liftUnit (jet (D.patch z.2) a (H.F z) (H.K z))

lemma frame_val (a : IX m) (z : I × X) (ha : z.2 ∈ b.L a) :
    (H.frame a z).val = jet (D.patch z.2) a (H.F z) (H.K z) :=
  liftUnit_val ((H.admits z).unit_here ha)

lemma fixed (z : I × X) :
    ∀ᶠ w in 𝓝 z, (D.patch z.2).Valid (H.F w) ∧
      (D.patch z.2).Agree (D.patch w.2) b w.2 (H.F w) :=
  Admission.local_eq (u := Prod.snd) H.admits continuousAt_snd
    H.cf.continuousAt H.ck.continuousAt

lemma cont_v (ha : z.2 ∈ interior (b.L a)) : ContinuousAt (H.v a) z := by
  apply (((H.admits z).valid_here.smooth a).continuousAt.comp H.cf.continuousAt).congr_of_eventuallyEq
  filter_upwards [H.fixed z,continuousAt_snd.eventually (isOpen_interior.eventually_mem ha)]
    with w e hw
  exact ((e.2.self_of_nhds (H.admits w).point a (interior_subset hw)).1).symm

lemma cont_edge (ha : z.2 ∈ interior (b.L a)) (hc : z.2 ∈ interior (b.L c)) :
    ContinuousAt (H.edge a c) z := by
  apply (((H.admits z).valid_here.arrow_cont a c).comp H.cf.continuousAt).congr_of_eventuallyEq
  filter_upwards [H.fixed z,continuousAt_snd.eventually (isOpen_interior.eventually_mem ha),
    continuousAt_snd.eventually (isOpen_interior.eventually_mem hc)] with w e hw he
  exact ((e.2.self_of_nhds (H.admits w).point a (interior_subset hw)).2 c
    (interior_subset he)).symm

lemma cont_frame (ha : z.2 ∈ interior (b.L a)) :
    ContinuousAt (H.frame a) z := by
  apply (continuousAt_liftUnit ((H.admits z).unit_here (interior_subset ha))).comp
    (f:=fun w : I × X => jet (D.patch w.2) a (H.F w) (H.K w))
  have he := jet_cont a (H.admits z).valid_here (H.K z)
  apply (he.comp (f:=fun w => (H.F w,H.K w)) (H.cf.continuousAt.prodMk H.ck.continuousAt)).congr_of_eventuallyEq
  filter_upwards [H.fixed z,continuousAt_snd.eventually (isOpen_interior.eventually_mem ha)]
    with w e hw
  have g := H.admits w
  exact (e.2.jet_eq e.1 g.valid_here g.point g.tangent (interior_subset hw)).symm

def charts : FramedCover n m (I × X) where
  U i := Prod.snd ⁻¹' interior (b.L i)
  isOpen i := isOpen_interior.preimage continuous_snd
  v := H.v
  a := H.edge
  M := H.frame
  cv _ _ h := (H.cont_v h).continuousWithinAt
  ca _ _ _ h := (H.cont_edge h.1 h.2).continuousWithinAt
  cM _ _ h := (H.cont_frame h).continuousWithinAt
  source i j z _ _ := (H.admits z).valid_here.src_eq i j
  target i j z _ _ := (H.admits z).valid_here.tgt_eq i j
  identity i z _ := (H.admits z).valid_here.self i
  product i j k z _ _ _ := (H.admits z).valid_here.prod i j k
  frame i j z hi hj := Units.ext (by
    rw [Units.val_mul,H.frame_val _ _ (interior_subset hi),H.frame_val _ _ (interior_subset hj)]
    exact jet_rule _ i j (H.admits z).valid_here _)
  w := d.w.comp ⟨_,continuous_snd⟩
  support i _ h := b.room i (continuous_snd.closure_preimage_subset
    {x | (d.w x).val i ≠ 0} h)

lemma slides : d.realize.Homotopic H.charts.pullEnd.realize := by
  apply FramedCover.slide d H.charts (fun _ _ => rfl)
  · intro i x hi
    change (D.patch x).read i (H.F (0,x)) = _
    rw [H.start]
    exact (D.fits_here x).read ((D.fits_here x).at_label hi)
  · intro i j x hi hj
    change (D.patch x).edge i j (H.F (0,x)) = _
    rw [H.start]
    have h := D.fits_here x
    exact h.edge_eq (h.at_label hi) (h.at_label hj)
  · intro i x hi
    apply Units.ext
    change (H.frame i (0,x)).val = _
    rw [H.frame_val _ _ (b.has x i hi),H.start,H.tangent]
    have h := D.fits_here x
    exact h.slope_eq (h.at_label hi)

end Motion

end Front
end FiniteOrderTools.FiniteGerms
