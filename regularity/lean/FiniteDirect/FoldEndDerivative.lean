import FiniteDirect.Order
import FiniteDirect.FoldEndMove
import FiniteDirect.FoldEndGate

/-! The slab map fixes every coordinate except the active one.
Its differential is a rank-one perturbation of the identity. -/
noncomputable section
namespace FiniteTransport.Box.Slab
open Filter Set Fold
open FiniteOrderTools.FiniteGerms.Front (unit_of_injective)
open scoped Topology ContDiff unitInterval

variable {n : ℕ} (D : Slab n) {a b δ : ℝ} {L H : Prop} (C : Cap a b δ L H)
    (c : ℝ)

private lemma shear {x e : E n} {g : E n → ℝ} (hg : DifferentiableAt ℝ g x)
    (hp : -1 < fderiv ℝ g x e) :
    IsUnit (fderiv ℝ (fun y => y + g y • e) x) := by
  let A := fderiv ℝ g x
  have hd : HasFDerivAt (fun y => y + g y • e)
      (ContinuousLinearMap.id ℝ _ + A.smulRight e) x :=
    (hasFDerivAt_id _).add (hg.hasFDerivAt.smul_const e)
  rw [hd.fderiv]
  apply unit_of_injective
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change v + A v • e = 0 at hv
  have hp' : 1 + A e ≠ 0 := by
    rw [add_comm]
    exact (neg_lt_iff_pos_add.mp hp).ne'
  have he := congrArg A hv
  rw [map_add,map_smul,smul_eq_mul,map_zero,← mul_one (A v),mul_assoc,one_mul,
    ← mul_add] at he
  have hz := (mul_eq_zero.mp he).resolve_right hp'
  rwa [hz,zero_smul,add_zero] at hv

def axis : E n := PiLp.single 2 D.r 1

lemma along_other (x : E n) (u : ℝ) {j : Fin n} (hj : j ≠ D.r) :
    (x + u • D.axis) j = x j := by
  change x j + u * EuclideanSpace.single D.r (1:ℝ) j = x j
  rw [PiLp.single_apply 2 ℝ,ite_eq_right hj,mul_zero,add_zero]

lemma along_self (x : E n) (u : ℝ) :
    (x + u • D.axis) D.r = x D.r + u := by
  change x D.r + u * EuclideanSpace.single D.r (1:ℝ) D.r = x D.r + u
  rw [PiLp.single_apply 2 ℝ,ite_eq_left rfl,mul_one]

def delta (t : ℝ) (x : E n) := t*c*D.gate δ x * (C.f (x D.r) - x D.r)

def compress (t : ℝ) (x : E n) := x + D.delta C c t x • D.axis

lemma delta_smooth : ContDiff ℝ ∞ (fun p : ℝ × E n => D.delta C c p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun x : E n => x D.r) := contDiff_piLp_apply 2
  exact ((contDiff_fst.mul contDiff_const).mul ((D.gate_smooth δ).comp contDiff_snd)).mul
    (((C.smooth.comp h).sub h).comp contDiff_snd)

lemma compress_smooth : ContDiff ℝ ∞ (fun p : ℝ × E n => D.compress C c p.1 p.2) :=
  contDiff_snd.add ((D.delta_smooth C c).smul (g := fun _ => D.axis) contDiff_const)

lemma delta_derivative (t : ℝ) (x : E n) :
    fderiv ℝ (D.delta C c t) x D.axis =
      (t*c*D.gate δ x) * (deriv C.f (x D.r)-1) := by
  let line (u : ℝ) := x + u • D.axis
  have h0 : line 0 = x := by simp [line]
  have h : HasDerivAt line D.axis 0 :=
    ((hasDerivAt_id' (0:ℝ)).smul_const D.axis).const_add x |>.congr_deriv (one_smul ..)
  have hd : ContDiff ℝ ∞ (D.delta C c t) :=
    (D.delta_smooth C c).comp (f := fun y => (t,y)) (contDiff_const.prodMk contDiff_id)
  have hj := ((hd.differentiable (by simp)) (line 0)).hasFDerivAt.comp_hasDerivAt 0 h
  rw [h0] at hj
  apply hj.unique
  have hy := (hasDerivAt_id' (0:ℝ)).const_add (x D.r)
  have hf := ((C.smooth.differentiable (by simp)) (x D.r + 0)).hasDerivAt
  have he := ((hf.comp 0 hy).sub hy).const_mul (t*c*D.gate δ x)
  rw [add_zero,mul_one] at he
  apply he.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro u
  have hu : D.gate δ (line u) = D.gate δ x :=
    D.gate_eq _ (fun _ hj => D.along_other x u hj)
  change t*c*D.gate δ (line u) * (C.f (line u D.r) - line u D.r) =
    t*c*D.gate δ x * (C.f (x D.r+u) - (x D.r+u))
  rw [hu,D.along_self]

lemma factor (hc : c ∈ Ico (0:ℝ) 1) (δ : ℝ) (t : I) (x : E n) :
    t.val*c*D.gate δ x ∈ Ico (0:ℝ) 1 := by
  have hp := mul_nonneg t.property.1 hc.1
  refine ⟨mul_nonneg hp (D.gate_range δ x).1,?_⟩
  exact (mul_le_of_le_one_right hp (D.gate_range δ x).2).trans_lt
    ((mul_le_of_le_one_left hc.1 t.property.2).trans_lt hc.2)

lemma compress_invert (hc : c ∈ Ico (0:ℝ) 1) (t : I) (x : E n) :
    IsUnit (fderiv ℝ (D.compress C c t.val) x) := by
  have hd : ContDiff ℝ ∞ (D.delta C c t.val) :=
    (D.delta_smooth C c).comp (f := fun y => (t.val,y)) (contDiff_const.prodMk contDiff_id)
  apply shear (hd.differentiable (by simp) x)
  rw [delta_derivative]
  have hg := D.factor c hc δ t x
  have hf : 0 ≤ deriv C.f (x D.r) := C.mono.deriv_nonneg
  linarith [mul_nonneg hg.1 hf,hg.2]

end FiniteTransport.Box.Slab
