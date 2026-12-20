import FiniteDirect.Order
import FiniteDirect.FrameMix

/-! The vertical differential of the mean chart is the inverse frame. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front

variable (g : Family n m) (x : Model n) (A : Coef n m)

def tangent (g : Family n m) (A : Coef n m) (x : Model n) : Op n :=
  ∑ b, (A b).comp (fderiv ℝ (g b).map x)

lemma tangent_has (h : ∀ b, x ∈ (g b).map.source) :
    HasFDerivAt (fun y => ∑ b, A b ((g b).map y)) (tangent g A x) x := by
  refine HasFDerivAt.fun_sum (fun b _ => ?_)
  exact (A b).hasFDerivAt.comp x
    (((g b).smooth.differentiableOn (by simp)).differentiableAt
      ((g b).map.open_source.mem_nhds (h b))).hasFDerivAt

lemma tangent_inj (h : ∀ b, x ∈ (g b).map.source) (u : Function.Injective (tangent g A x)) :
    Function.Injective (fderiv ℝ (blend g) (A,x)) := by
  let T := fderiv ℝ (blend g) (A,x)
  have hd : HasFDerivAt (blend g) T (A,x) :=
    ((blend_smooth g (A,x) h).differentiableAt (by simp)).hasFDerivAt
  have hf (v : Param n m) : (T v).1 = v.1 :=
    DFunLike.congr_fun (hd.fst.unique hasFDerivAt_fst) v
  have hs := hd.snd.comp x (f := fun z => (A,z)) (hasFDerivAt_prodMk_right (𝕜:=ℝ) A x)
  have he (v : Model n) : (T (0,v)).2 = tangent g A x v :=
    DFunLike.congr_fun (hs.unique (tangent_has g x A h)) v
  refine (injective_iff_map_eq_zero T).mpr ?_
  rintro ⟨B,v⟩ hv
  have hb : B = 0 := (hf (B,v)).symm.trans (congrArg Prod.fst hv)
  subst B
  have hz := he v
  rw [hv,Prod.snd_zero] at hz
  exact Prod.ext rfl (u (hz.symm.trans (map_zero _).symm))

lemma blend_chart (h : ∀ b, x ∈ (g b).map.source) (u : IsUnit (tangent g A x)) :
    ∃ p : Chart (Param n m), (A,x) ∈ p.map.source ∧ (p.map : Param n m → Param n m) = blend g := by
  apply chart_of_unit (blend_smooth_near g (A,x) h)
  apply unit_of_injective
  apply tangent_inj g x A h
  obtain ⟨a,ha⟩ := u
  rw [←ha]
  exact (ContinuousLinearEquiv.ofUnit a).injective

variable (d : FramedCover n m X) (y : X) (M : FiniteGerms.GL (Model n))

lemma tangent_center
    (e : ∀ b, (d.w y).val b ≠ 0 →
      fderiv ℝ (g b).map x * M.val = (d.M b y).val) :
    tangent g (central d y).1 x = (M⁻¹).val := by
  have s (b : IX m) : ((central d y).1 b).comp (fderiv ℝ (g b).map x) =
      (d.w y).val b • (M⁻¹).val := by
    rw [central_fst]
    change ((d.w y).val b • ((d.M b y)⁻¹).val) * fderiv ℝ (g b).map x = _
    rw [smul_mul_assoc]
    by_cases h : (d.w y).val b = 0
    · rw [h,zero_smul,zero_smul]
    have q := congrArg (fun a => ((d.M b y)⁻¹).val * a) (e b h)
    rw [←mul_assoc,Units.inv_mul] at q
    rw [←one_mul ((M⁻¹).val),←q,mul_assoc,Units.mul_inv,mul_one]
  unfold tangent
  rw [Finset.sum_congr rfl (fun b _ => s b),← Finset.sum_smul,(d.w y).property.2,one_smul]

end Front
end FiniteOrderTools.FiniteGerms
