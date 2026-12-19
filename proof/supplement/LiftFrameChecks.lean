import LiftFrameJoint

/-!
# Interface and axiom checks for compact-parameter framing
-/
noncomputable section
namespace HaefligerThurston.Geometric
open scoped Topology unitInterval
open ReadCut

example {n : ℕ} {X : Type} [MetricSpace X] [CompactSpace X] (f : C(X,Framed n)) :
    ∃ F : ∀ x, Frame (normalBundle n (f x).val.1),
      ∃ hM : ∀ r, ContinuousOn (fun x => (F x).M r)
        {x | Live (bar (Geometric.GL (Model n))) r (normalBundle n (f x).val.1)},
        f.Homotopic ⟨fun x => (F x).point,
          Frame.continuous_point F f.continuous.subtype_val.fst hM⟩ :=
  can_frame f

example {n : ℕ} {X : Type} [MetricSpace X] [CompactSpace X] (f : C(X,Framed n)) :
    ∃ F : ∀ x, Frame (normalBundle n (f x).val.1),
      ∃ hM : ∀ r, ContinuousOn (fun x => (F x).M r)
        {x | Live (bar (Geometric.GL (Model n))) r (normalBundle n (f x).val.1)},
      ∃ H : f.Homotopy ⟨fun x => (F x).point,
        Frame.continuous_point F f.continuous.subtype_val.fst hM⟩,
        ∀ (s : I) (x : X), (H (s,x)).val.1 = (f x).val.1 :=
  can_frame_over f

#print axioms LiftFrame.weights
#print axioms LiftFrame.weights_zero
#print axioms LiftFrame.weights_face
#print axioms LiftFrame.weights_cont
#print axioms LiftFrame.ratios
#print axioms LiftFrame.append
#print axioms LiftFrame.cone
#print axioms LiftFrame.cone_zero
#print axioms LiftFrame.cone_one
#print axioms LiftFrame.cone_face
#print axioms LiftFrame.cone_cont
#print axioms FramedString.point
#print axioms FramedString.point_fst
#print axioms FramedString.point_snd
#print axioms FramedString.drop
#print axioms FramedString.point_face
#print axioms FramedString.continuous_point
#print axioms FramedString.continuousOn_point
#print axioms FramedString.point_congr
#print axioms LiftFrame.anchored
#print axioms LiftFrame.anchored_at
#print axioms LiftFrame.anchored_cont
#print axioms LiftFrame.anchored_start
#print axioms LiftFrame.anchored_end
#print axioms LiftFrame.anchored_change
#print axioms Frame
#print axioms Frame.agrees
#print axioms Frame.cone
#print axioms Frame.cone_at
#print axioms Frame.cone_zero
#print axioms Frame.cone_one
#print axioms Frame.cone_eq
#print axioms Frame.continuous_cone
#print axioms Frame.point
#print axioms Frame.point_fst
#print axioms Frame.point_snd
#print axioms Frame.continuous_point
#print axioms FramedString.point_eq_frame
#print axioms LiftFrame.Ready.start
#print axioms LiftFrame.Ready.move
#print axioms LiftFrame.sweep
#print axioms LiftFrame.advance
#print axioms LiftFrame.lift_paths
#print axioms LiftFrame.square
#print axioms LiftFrame.idempotent
#print axioms LiftFrame.unitLoop
#print axioms LiftFrame.cone_terminal
#print axioms LiftFrame.unitLoop_null
#print axioms LiftFrame.family_square
#print axioms Frame.rebase
#print axioms Frame.rebase_cone
#print axioms can_cone
#print axioms can_frame_over
#print axioms can_frame
#print axioms LiftFrame.joint_open
#print axioms Frame.continuous_joint
#print axioms can_frame_joint

end HaefligerThurston.Geometric
