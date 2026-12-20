import ThinArrayCost

/-!
# A concrete cuttable thin mark

The compact region is an anisotropic box with one or several narrow
directions, arbitrary passive directions and a radius independent of
the slot. Its cutoffs come from one fixed smooth bump in rescaled
coordinates.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter Set Metric Real
open scoped ContDiff

variable {I D P : Type} [NormedAddCommGroup D] [NormedAddCommGroup P] {a : Weight I}
  {w : Witness a} {R : ℝ}

lemma box_slack {u : ℝ} (hu : 0 ≤ u) {z y : D × P} (hz : z ∈ box D P u R)
    (hy : dist y z ≤ exp (-u)) : y ∈ box D P u (R+1) := by
  obtain ⟨hz₁,hz₂⟩ := box_iff.mp hz
  rw [Prod.dist_eq] at hy
  have e := le_of_max_le_left hy
  have f := le_of_max_le_right hy
  rw [dist_eq_norm] at e f
  rw [box_iff]
  refine ⟨?_,?_⟩
  · linarith [norm_le_norm_sub_add y.1 z.1]
  · linarith [norm_le_norm_sub_add y.2 z.2,exp_le_one_iff.mpr (neg_nonpos.mpr hu)]

def thinRegion (a : Weight I) (D P : Type) [NormedAddCommGroup D] [NormedAddCommGroup P] :
    Region a (D × P) where
  zone w R i := box D P (w.val i) R
  grow := by
    intro w v e R S hr hs i
    exact box_le (e i) hr hs
  slack w R hr :=
    ⟨R+1,by positivity,Eventually.of_forall (fun i _ hz _ hy => box_slack (w.nonneg i) hz hy)⟩

variable [NormedSpace ℝ D] [NormedSpace ℝ P] [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

lemma stretch_box_iff (t R : ℝ) (z : D × P) :
    stretch D P t z ∈ closedBall 0 R ↔ z ∈ box D P t R := by
  constructor
  · intro h
    simpa using shrink_maps t R h
  · exact fun h => stretch_maps t R h

theorem thin_cuttable (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    (thinRegion a D P).Cuttable := by
  intro w R hr
  let φ : ContDiffBump (0:D × P) := ⟨R+1,R+2,by linarith,by linarith⟩
  refine ⟨R+2,fun i => φ ∘ (stretch D P (w.val i)).toContinuousLinearMap,by linarith,
    CostField.linear φ.contDiff φ.hasCompactSupport _
      (stretch_cost (fun i => (abs_of_nonneg (w.nonneg i)).le)),?_⟩
  refine Eventually.of_forall (fun i => ⟨?_,?_,?_⟩)
  · intro z hz
    apply φ.one_of_mem_closedBall
    apply closedBall_subset_closedBall (show R ≤ R+1 by linarith)
    exact stretch_maps _ _ hz
  · intro z hz
    apply φ.zero_of_le_dist
    have hn : stretch D P (w.val i) z ∉ closedBall 0 (R+2) :=
      fun e => hz ((stretch_box_iff _ _ _).mp e)
    rw [mem_closedBall] at hn
    exact (not_le.mp hn).le
  · exact ⟨R+2,fun _ hz => mem_closedBall_zero_iff.mp
      (box_ball (w.nonneg i) (by linarith) hz)⟩

end HaefligerThurston.ThinArray
