import FiniteDirect.Order
import FiniteDirect.GermBallSimplex

/-!
# The simplex and its rim are the Euclidean ball and sphere

The first homeomorphism takes the barycenter to zero and sends each
ray to a ray. The second is its exact restriction, so the two maps
commute with the boundary inclusions pointwise.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open Hur

namespace Radial

def ballEquiv (k : ℕ) : S (k+1) ≃ ↥(Metric.closedBall (0 : Model (k+1)) 1) where
  toFun t := ⟨outward (project t),by
    rw [Metric.mem_closedBall,dist_zero_right,norm_outward]
    exact radius_project_le t⟩
  invFun z := restorePoint (inward z.val) (by
    rw [radius_inward]
    simpa only [Metric.mem_closedBall,dist_zero_right] using z.property)
  left_inv t := by
    apply Subtype.ext
    change restore (inward (outward (project t))) = _
    rw [inward_outward,restore_project]
  right_inv z := by
    apply Subtype.ext
    exact (congrArg outward (project_restorePoint _ _)).trans (outward_inward z.val)

omit [FiniteDirect.Regularity] in
lemma ballEquiv_cont (k : ℕ) : Continuous (ballEquiv k) :=
  ((outward_cont k).comp (project_cont k)).subtype_mk _

end Radial

/-- The closed simplex as a Euclidean closed ball in the same dimension. -/
def ballHomeo (k : ℕ) : S (k+1) ≃ₜ ↥(Metric.closedBall (0 : Model (k+1)) 1) :=
  (Radial.ballEquiv_cont k).homeoOfEquivCompactToT2

omit [FiniteDirect.Regularity] in
lemma ball_val (k : ℕ) (t : S (k+1)) :
    (ballHomeo k t).val = Radial.outward (Radial.project t) := rfl

omit [FiniteDirect.Regularity] in
lemma ball_rim (k : ℕ) (t : S (k+1)) : Rim t ↔ ‖(ballHomeo k t).val‖ = 1 := by
  rw [ball_val,Radial.norm_outward]
  exact Radial.rim_iff_radius t

/-- Inclusion of the Euclidean sphere in the closed ball. -/
def sphereInclusion (k : ℕ) : C(↥(Metric.sphere (0 : Model (k+1)) 1),
    ↥(Metric.closedBall (0 : Model (k+1)) 1)) :=
  ⟨fun z => ⟨z.val,Metric.sphere_subset_closedBall z.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The restriction of the ball homeomorphism to the union of the faces. -/
def sphereHomeo (k : ℕ) :
    SphereGlue.Edge k ≃ₜ ↥(Metric.sphere (0 : Model (k+1)) 1) where
  toFun t := ⟨(ballHomeo k t.val).val,by
    rw [Metric.mem_sphere,dist_zero_right]
    exact (ball_rim k t.val).mp t.property⟩
  invFun z := ⟨(ballHomeo k).symm (sphereInclusion k z),by
    rw [ball_rim,Homeomorph.apply_symm_apply]
    change ‖z.val‖ = 1
    simpa only [Metric.mem_sphere,dist_zero_right] using z.property⟩
  left_inv t := Subtype.ext ((ballHomeo k).symm_apply_apply t.val)
  right_inv z := by
    have h := congrArg Subtype.val ((ballHomeo k).apply_symm_apply (sphereInclusion k z))
    exact Subtype.ext h
  continuous_toFun := (continuous_subtype_val.comp
    ((ballHomeo k).continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((ballHomeo k).symm.continuous.comp
    (sphereInclusion k).continuous).subtype_mk _

omit [FiniteDirect.Regularity] in
lemma sphere_val (k : ℕ) (t : SphereGlue.Edge k) :
    (sphereHomeo k t).val = (ballHomeo k t.val).val := rfl

omit [FiniteDirect.Regularity] in
lemma sphere_inclusion (k : ℕ) (t : SphereGlue.Edge k) :
    sphereInclusion k (sphereHomeo k t) = ballHomeo k t.val := rfl

omit [FiniteDirect.Regularity] in
lemma sphere_symm (k : ℕ) (z : ↥(Metric.sphere (0 : Model (k+1)) 1)) :
    ((sphereHomeo k).symm z).val = (ballHomeo k).symm (sphereInclusion k z) := rfl

variable {k : ℕ} {X : Type*} [TopologicalSpace X]

omit [FiniteDirect.Regularity] in
/-- A prescribed sphere map extends to the Euclidean ball exactly when
its pullback extends from the rim to the simplex. -/
lemma extends_ball_iff (f : C(↥(Metric.sphere (0 : Model (k+1)) 1),X)) :
    (∃ g : C(↥(Metric.closedBall (0 : Model (k+1)) 1),X),
      ∀ z, g (sphereInclusion k z) = f z) ↔
    ∃ g : C(S (k+1),X), ∀ t : SphereGlue.Edge k, g t.val = f (sphereHomeo k t) := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨g.comp ⟨(ballHomeo k),(ballHomeo k).continuous⟩,fun t => h (sphereHomeo k t)⟩
  · rintro ⟨g,h⟩
    refine ⟨g.comp ⟨(ballHomeo k).symm,(ballHomeo k).symm.continuous⟩,fun z => ?_⟩
    exact (h ((sphereHomeo k).symm z)).trans (congrArg f ((sphereHomeo k).apply_symm_apply z))

omit [FiniteDirect.Regularity] in
/-- Transfer any extension theorem for the simplex to the round ball. -/
lemma ball_extension (h : ∀ f : C(SphereGlue.Edge k,X),
    ∃ g : C(S (k+1),X), ∀ t : SphereGlue.Edge k, g t.val = f t)
    (f : C(↥(Metric.sphere (0 : Model (k+1)) 1),X)) :
    ∃ g : C(↥(Metric.closedBall (0 : Model (k+1)) 1),X),
      ∀ z, g (sphereInclusion k z) = f z :=
  (extends_ball_iff f).mpr (h (f.comp ⟨(sphereHomeo k),(sphereHomeo k).continuous⟩))

end FiniteOrderTools.FiniteGerms
