import ThinGLGenerate
import ThinScaleStable

/-!
# Representing the positive generators on any normed narrow space

The coordinate equivalence is fixed, with no isometry requirement.
The physical direction of a coordinate row is divided by its norm;
the transverse functional receives the reciprocal adjustment.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Rows
open Rapid Placement.Linear AffinePlot

variable {I J D P E : Type} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {L : I → Form J} {d : I → ℝ} {p : ℕ} {f : I → Operator J}

def Represents (e : D ≃L[ℝ] Vec J) (f : I → Operator J) (φ : I → Spatial (D × P)) : Prop :=
  ∀ i z, (φ i).perm z = (e.symm (f i (e z.1)),z.2)

lemma direction (e : D ≃L[ℝ] Vec J) (j : J) (hl : Moderate a.val (fun i => ‖L i‖))
    (hs : ∀ i, L i (unit j) = 1) (hd : Positive a d)
    (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    ∃ V : Direction a D, Represents e (fun i => rankOne j (L i) (d i)) (V.scale hd P) := by
  let v := e.symm (unit j)
  have ev : e v = unit j := e.apply_symm_apply _
  have hp : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro h
    rw [h,map_zero] at ev
    exact zero_ne_one ((congrArg (fun x => x j) ev).trans (same j))
  let s := ‖v‖
  let K := fun i => s • ((L i).comp e.toContinuousLinearMap)
  have hk : Moderate a.val (fun i => ‖K i‖) := by
    apply moderate_smaller ((Moderate.const _ (norm_nonneg s)).mul
      (hl.mul (Moderate.const _ (norm_nonneg e.toContinuousLinearMap)))) (fun _ => norm_nonneg _)
    intro i
    change ‖s • _‖ ≤ ‖s‖ * (‖L i‖ * ‖e.toContinuousLinearMap‖)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
  have h₀ (i) : K i (s⁻¹ • v) = 1 := by
    change s * L i (e (s⁻¹ • v)) = 1
    rw [map_smul,ev,map_smul,hs,smul_eq_mul,mul_one,mul_inv_cancel₀ hp.ne']
  have hv : ‖s⁻¹ • v‖ = 1 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hp.le,inv_mul_cancel₀ hp.ne']
  let V : Direction a D := ⟨_,hv,K,h₀,hk⟩
  refine ⟨V,?_⟩
  intro i z
  rw [Direction.scale_apply,rankOne_apply,map_add,e.symm_apply_apply,map_smul]
  apply Prod.ext
  · change z.1 + ((d i-1)*(s*L i (e z.1))) • (s⁻¹ • v) =
      z.1 + ((d i-1) * L i (e z.1)) • v
    rw [← mul_smul,mul_assoc,mul_right_comm s _ s⁻¹,mul_inv_cancel₀ hp.ne',one_mul]
  simp

def identity (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Spatial E :=
  ⟨Equiv.refl _,contDiff_id,contDiff_id⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

lemma identity_linear (z : (ordinary E).A) : (identity E).ordinaryMap.linear z = z := by
  apply Model.on_gen (g:=AddMonoidHom.id _)
  intro n x
  rw [Model.Map.linear_gen,AddMonoidHom.id_apply]
  apply congrArg Model.gen
  exact Plot.ext (fun _ => Subtype.ext (Equiv.ext fun _ => rfl))

lemma identity_stable (a : Weight I) (p : ℕ)
    (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Stable a p (fun _ => identity (D × P)) := by
  let M := family a D P
  let k : Model.Map M M := ⟨fun x => x,fun _ => rfl,fun _ _ => rfl⟩
  have e (z : M.A) : k.linear z = z := by
    apply Model.on_gen (g:=AddMonoidHom.id _)
    intro n x
    exact Model.Map.linear_gen k x
  refine ⟨k,fun i z => ?_,fun x => ?_⟩
  · rw [e,identity_linear]
  obtain ⟨z,rfl⟩ := M.complex.cls_surj _ x
  rw [Assembly.ChainMap.map_cls]
  exact congrArg (M.complex.cls p) (Subtype.ext (e _))

theorem realize (e : D ≃L[ℝ] Vec J) (h : Generated a f)
    (low : ∀ b : Weight I, Lower b D P (p+1)) :
    ∃ φ : I → Spatial (D × P), Stable a (p+1) φ ∧ Represents e f φ := by
  induction h with
  | refl =>
    refine ⟨_,identity_stable a _ D P,?_⟩
    intro i z
    rw [LinearMap.id_apply,e.symm_apply_apply]
    rfl
  | step j L d hl hs hd =>
    obtain ⟨V,hV⟩ := direction e j hl hs hd P
    exact ⟨_,V.stable hd P low,hV⟩
  | mul h k ih ik =>
    obtain ⟨φ,hφ,eφ⟩ := ih
    obtain ⟨ψ,hψ,eψ⟩ := ik
    refine ⟨_,hφ.after hψ,?_⟩
    intro i z
    change (φ i).perm ((ψ i).perm z) = _
    rw [eψ,eφ,LinearMap.comp_apply,e.apply_symm_apply]

end HaefligerThurston.ThinArray.Internal.Rows
