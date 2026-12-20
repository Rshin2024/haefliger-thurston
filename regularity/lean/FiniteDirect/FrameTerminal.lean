import FiniteDirect.Order
import FiniteDirect.FrameSegment
import FiniteDirect.ReadCutGermCone
import FiniteDirect.FastCone

/-!
# Contraction by local coordinates at the terminal end

A single global parameter and its frame are compared to the endpoint by
taking germs of the new charts. The comparison holds on neighborhoods,
including across the changes of anchored system.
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

variable {δ : ℝ} {A : Aim b δ} {R : C(X,Model n)} {M : C(X,FiniteGerms.GL (Model n))}

structure EndData (A : Aim b δ) (R : C(X,Model n)) (M : C(X,FiniteGerms.GL (Model n))) where
  curve : X → Model n → Param n m
  smooth : ∀ x, ContDiff ℝ FiniteDirect.order (curve x)
  fixed : ∀ x, ∀ᶠ y in 𝓝 x, curve x =ᶠ[𝓝 (R y)] curve y
  value : ∀ x, curve x (R x) = A.Q x
  tangent : ∀ x, (fderiv ℝ (curve x) (R x)).comp (M x).val = A.T x
  permit : ∀ x, ∀ᶠ v in 𝓝 (R x), b.Permitted x (curve x v)

namespace EndData
variable (e : EndData A R M) (h : Radius D δ)

def fn (D : Registry b) (a : IX m) (x : X) := (D.patch x).read a ∘ e.curve x

include h in
lemma valid (A : Aim b δ) (x : X) : (D.patch x).Valid (A.Q x) :=
  (h x _ _ (A.small x) (A.errors x)).valid _ (D.picked x)

lemma tends (x : X) : Tendsto (e.curve x) (𝓝 (R x)) (𝓝 (A.Q x)) := by
  rw [←e.value x]
  exact (e.smooth x).continuous.continuousAt

include h in
lemma on_germ (a : IX m) (x : X) : ∀ᶠ v in 𝓝 (R x), ContDiffAt ℝ FiniteDirect.order (e.fn D a x) v := by
  filter_upwards [(e.tends x).eventually (valid h A x).near] with v hv
  exact (hv.smooth a).comp v (e.smooth x).contDiffAt

include h in
lemma same_chart (a : IX m) (x : X) (ha : x ∈ interior (b.L a)) :
    ∀ᶠ y in 𝓝 x, e.fn D a x =ᶠ[𝓝 (R y)] e.fn D a y := by
  have hz : ∀ᶠ y in 𝓝 x, Good D x (A.Q y) (A.T y) :=
    (A.cQ.continuousAt.prodMk A.cT.continuousAt).eventually
      (h x _ _ (A.small x) (A.errors x)).near
  filter_upwards [D.near_pick x,b.near x,hz,e.fixed x] with y hy hb hg he
  have eq := hg.agree _ _ (D.picked x) hy
  filter_upwards [(e.tends y).eventually eq,e.permit y,he] with v ht hv heq
  change (D.patch x).read a (e.curve x v) = (D.patch y).read a (e.curve y v)
  rw [heq]
  exact (ht (b.tighter hb hv) a (interior_subset ha)).1

include h in
lemma frame_id (a : IX m) (x : X) :
    fderiv ℝ (e.fn D a x) (R x) * (M x).val = jet (D.patch x) a (A.Q x) (A.T x) := by
  have hd := (valid h A x).smooth a
  have hv : DifferentiableAt ℝ ((D.patch x).read a) (e.curve x (R x)) := by
    rw [e.value]
    exact hd.differentiableAt (by simp)
  unfold fn
  rw [fderiv_comp _ hv ((e.smooth x).differentiable (by simp) _),e.value,←e.tangent]
  rfl

lemma coords : Fast.Coordinates (A.path h).charts.pullEnd R M (e.fn D) := by
  refine ⟨fun a x _ => e.on_germ h a x,fun a x ha => e.same_chart h a x ha,?_,?_,?_⟩
  · intro i x _
    change (D.patch x).read i (e.curve x (R x)) = (D.patch x).read i ((A.path h).F (1,x))
    rw [e.value,A.path_Q]
  · intro i x hi
    change fderiv ℝ (e.fn D i x) (R x) * (M x).val = ((A.path h).frame i (1,x)).val
    rw [(A.path h).frame_val i (1,x) (interior_subset hi),A.path_Q,A.path_T]
    exact e.frame_id h i x
  · intro i j x _ _
    have hv := (A.path h).admits (1,x)
    refine ⟨(D.patch x).switch i j,hv.valid_here.domain i j,hv.valid_here.arrow i j,?_⟩
    filter_upwards [(e.tends x).eventually (valid h A x).near] with v hc
    exact hc.change_read i j

include e h in
lemma contract {w : Model n × FiniteGerms.GL (Model n)}
    (hw : (R.prodMk M).Homotopic (ContinuousMap.const X w)) :
    ∃ y, d.realize.Homotopic (ContinuousMap.const X y) := by
  obtain ⟨y,hy⟩ := (e.coords h).cone.contract hw
  exact ⟨y,(A.path h).slides.trans hy⟩
end EndData

end Front
end FiniteOrderTools.FiniteGerms
