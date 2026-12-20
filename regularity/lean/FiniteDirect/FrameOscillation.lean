import FiniteDirect.Order
import FiniteDirect.FrameTerminal
import FiniteDirect.FastAdjust

/-!
# The endpoint in a fast coordinate

The rapid local diffeomorphism keeps the added spatial term small.
Its inverse derivative suppresses the derivative of the Cʳ
approximant when the frame is compared with the vertical one.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open Hur.SphereGlue

variable {i : ℕ} {d : FramedCover n m (Edge i)} {b : Buffer d} {δ : ℝ}
    (S : SmoothLift b δ) (Φ : Model n → Model n)
    (M : C(Edge i,FiniteGerms.GL (Model n)))

namespace SmoothLift

def curve (x : Edge i) (u : Model n) := S.W x u + vert n m (Φ u)

def correction (x : Edge i) : Inc n m := (fderiv ℝ (S.W x) (S.r x)).comp (M x).val

lemma curve_smooth (h : ContDiff ℝ FiniteDirect.order Φ) (x : Edge i) :
    ContDiff ℝ FiniteDirect.order (S.curve Φ x) :=
  (S.smooth x).add ((vert n m).contDiff.comp h)

lemma curve_fixed (x : Edge i) : ∀ᶠ y in 𝓝 x, S.curve Φ x =ᶠ[𝓝 (S.r y)] S.curve Φ y := by
  filter_upwards [S.agree x] with y hy
  exact hy.add EventuallyEq.rfl

lemma curve_permission (x : Edge i) :
    ∀ᶠ z in 𝓝 (S.r x), b.Permitted x (S.curve Φ x z) :=
  (S.permit x).mono fun z hz => hz.add (Buffer.Permitted.right b x (Φ z))

lemma curve_cont (h : ContDiff ℝ FiniteDirect.order Φ) :
    Continuous (fun x => S.curve Φ x (S.r x)) :=
  S.continuous_value.add ((vert n m).continuous.comp (h.continuous.comp S.r.continuous))

lemma cor_cont : Continuous (S.correction M) :=
  S.continuous_derivative.clm_comp (Units.continuous_val.comp M.continuous)

lemma tangent_cont : Continuous (fun x => vert n m + S.correction M x) := by
  let _ : ContinuousAdd (Inc n m) :=
    (inferInstance : IsTopologicalAddGroup (Inc n m)).toContinuousAdd
  exact (continuous_const (y:=vert n m)).add (S.cor_cont M)

lemma tangent_support (x : Edge i) (v : Model n) :
    b.Permitted x ((vert n m + S.correction M x) v) :=
  (Buffer.Permitted.right b x v).add (S.derivative_permitted x ((M x).val v))

lemma tangent_calc (h : ContDiff ℝ FiniteDirect.order Φ)
    (hinv : ∀ x, ((M x)⁻¹).val = fderiv ℝ Φ (S.r x)) (x : Edge i) :
    (fderiv ℝ (S.curve Φ x) (S.r x)).comp (M x).val = vert n m + S.correction M x := by
  have hs := ((S.smooth x).differentiable (by simp) (S.r x)).hasFDerivAt
  have hd := ((h.differentiable (by simp)) (S.r x)).hasFDerivAt
  have ht := hs.add ((vert n m).hasFDerivAt.comp (S.r x) hd)
  change HasFDerivAt (S.curve Φ x) _ _ at ht
  rw [ht.fderiv,←hinv]
  apply ContinuousLinearMap.ext
  intro v
  have e : ((M x)⁻¹).val ((M x).val v) = v := DFunLike.congr_fun (M x).inv_val v
  simp only [ContinuousLinearMap.comp_apply,add_apply,e]
  exact add_comm _ _
end SmoothLift

end Front
end FiniteOrderTools.FiniteGerms
