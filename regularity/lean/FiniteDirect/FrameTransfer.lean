import FiniteDirect.Order
import FiniteDirect.FrameTolerance

/-! Two local solutions give exactly the same jet along allowed directions. -/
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

lemma Patch.Agree.jet_eq (h : p.Agree q b x C) (hp : p.Valid C) (hq : q.Valid C)
    (hC : b.Permitted x C) (hJ : ∀ v, b.Permitted x (J v)) (ha : x ∈ b.L a) :
    jet p a C J = jet q a C J := by
  let e (v : Model n) := C + J v
  have e0 : e 0 = C := by simp [e]
  have de : HasFDerivAt e J 0 := J.hasFDerivAt.const_add _
  have t : Tendsto e (𝓝 0) (𝓝 C) := e0 ▸ de.continuousAt.tendsto
  have eq : p.read a ∘ e =ᶠ[𝓝 0] q.read a ∘ e := by
    filter_upwards [t.eventually h] with v hv
    exact (hv (hC.add (hJ v)) a ha).1
  have dm (r : Patch n m) (hr : r.Valid C) :
      HasFDerivAt (r.read a ∘ e) (jet r a C J) 0 := by
    rw [←e0] at hr ⊢
    exact ((hr.smooth a).differentiableAt (by simp)).hasFDerivAt.comp 0 de
  exact ((dm p hp).congr_of_eventuallyEq eq.symm).unique (dm q hq)

def liftUnit (A : Op n) : FiniteGerms.GL (Model n) := by
  classical
  exact if h : IsUnit A then h.unit else 1

omit [FiniteDirect.Regularity] in
lemma liftUnit_val {A : Op n} (h : IsUnit A) : (liftUnit A).val = A := by
  simp only [liftUnit,h,↓reduceDIte,h.unit_spec]

omit [FiniteDirect.Regularity] in
lemma continuousAt_liftUnit {A : Op n} (h : IsUnit A) : ContinuousAt liftUnit A := by
  apply (Units.isOpenEmbedding_val (R := Op n)).isEmbedding.continuousAt_iff.mpr
  apply continuousAt_id.congr_of_eventuallyEq
  filter_upwards [Units.isOpen.eventually_mem h] with v hv
  exact liftUnit_val hv

structure Admission (D : Registry b) (x : X) (C : Param n m) (J : Inc n m) : Prop extends
    Good D x C J where
  point : b.Permitted x C
  tangent : ∀ v, b.Permitted x (J v)

namespace Admission

lemma valid_here (h : Admission D x C J) : (D.patch x).Valid C :=
  h.valid _ (D.picked x)

lemma unit_here (h : Admission D x C J) (ha : x ∈ b.L a) :
    IsUnit (jet (D.patch x) a C J) := h.unit _ (D.picked x) _ ha

lemma comparison (h : Admission D x C J) {y : X}
    (hy : x ∈ D.area (D.pick y)) :
    (D.patch x).Agree (D.patch y) b x C :=
  h.agree _ _ (D.picked x) hy

variable {Z : Type} [TopologicalSpace Z] {u : Z → X}
    {F : Z → Param n m} {K : Z → Inc n m} {z : Z}

lemma local_eq (h : ∀ w, Admission D (u w) (F w) (K w))
    (hu : ContinuousAt u z) (hf : ContinuousAt F z) (hk : ContinuousAt K z) :
    ∀ᶠ w in 𝓝 z, (D.patch (u z)).Valid (F w) ∧
      (D.patch (u z)).Agree (D.patch (u w)) b (u w) (F w) := by
  filter_upwards [hu.eventually (D.near_pick (u z)),hu.eventually (b.near (u z)),
    (hf.prodMk hk).eventually (h z).toGood.near] with w h₁ h₂ hw
  exact ⟨hw.valid _ (D.picked _),(hw.agree _ _ (D.picked _) h₁).tighter h₂⟩

end Admission

end Front
end FiniteOrderTools.FiniteGerms
