import FiniteDirect.Order
import FiniteDirect.FrameMotion

/-!
# From an admissible endpoint to a motion

The open neighborhood has been chosen using both components. Straight
segments remain within the two balls, and the support equations are
linear in the coefficients.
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


section Segment
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def line (f g : X → V) (z : I × X) := f z.2 + z.1.val • (g z.2 - f z.2)

omit [FiniteDirect.Regularity] in
lemma line_cont {f g : X → V} (hf : Continuous f) (hg : Continuous g) :
    Continuous (line f g) :=
  (hf.comp continuous_snd).add (continuous_fst.subtype_val.smul
    ((hg.comp continuous_snd).sub (hf.comp continuous_snd)))

omit [FiniteDirect.Regularity] [TopologicalSpace X] in
lemma line_zero (f g : X → V) (x : X) : line f g (0,x) = f x := by simp [line]
omit [FiniteDirect.Regularity] [TopologicalSpace X] in
lemma line_one (f g : X → V) (x : X) : line f g (1,x) = g x := by simp [line]

omit [FiniteDirect.Regularity] [TopologicalSpace X] in
lemma line_dist (f g : X → V) (z : I × X) : ‖line f g z - f z.2‖ ≤ ‖g z.2 - f z.2‖ := by
  unfold line
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) z.1.property.2

end Segment

def Radius (D : Registry b) (δ : ℝ) :=
  ∀ x (C : Param n m) (J : Inc n m),
      ‖C - central d x‖ < δ → ‖J - vert n m‖ < δ → Good D x C J

structure Aim (b : Buffer d) (δ : ℝ) where
  Q : X → Param n m
  T : X → Inc n m
  cQ : Continuous Q
  cT : Continuous T
  perm : ∀ x, b.Permitted x (Q x)
  directions : ∀ x v, b.Permitted x (T x v)
  small : ∀ x, ‖Q x - central d x‖ < δ
  errors : ∀ x, ‖T x - vert n m‖ < δ

namespace Aim
variable {δ : ℝ} (A : Aim b δ)

def path (h : Radius D δ) : Motion D where
  F := line (central d) A.Q
  K := line (fun _ => vert n m) A.T
  cf := line_cont (central_cont d) A.cQ
  ck := line_cont continuous_const A.cT
  start := line_zero _ _
  tangent := line_zero _ _
  admits z := by
    refine ⟨h z.2 _ _ ((line_dist (central d) A.Q z).trans_lt (A.small z.2))
      ((line_dist (fun _ => vert n m) A.T z).trans_lt (A.errors z.2)),?_,?_⟩
    · exact (b.permitted_center z.2).add (((A.perm z.2).sub (b.permitted_center z.2)).smul z.1.val)
    · intro v
      have hv := Buffer.Permitted.right b z.2 v
      exact hv.add ((((A.directions z.2 v).sub hv)).smul z.1.val)

lemma path_Q (h : Radius D δ) (x : X) : (A.path h).F (1,x) = A.Q x :=
  line_one (central d) A.Q x

lemma path_T (h : Radius D δ) (x : X) : (A.path h).K (1,x) = A.T x :=
  line_one (fun _ => vert n m) A.T x

end Aim

end Front
end FiniteOrderTools.FiniteGerms
