import FiniteDirect.Order
import FiniteDirect.FramePatchRegular

/-! Recovery of the original transverse data at the central parameter. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front
namespace Patch
variable {d : FramedCover n m X} {b : Buffer d} {x : X}
variable {p q : Patch n m} {i j k : IX m} {C : Param n m}

open Nerve

lemma ratio_eq {u v w : Model n} (a : Link u v) (z : Link u w)
    {t : Arrow (Model n)} (hs : src t = v) (ht : tgt t = w)
    (h : RepresentsProduct a.val t z.val) : (a.ratio z).val = t := by
  let e : Link v w := ⟨t,hs,ht⟩
  have he : a.follow e = z := Link.ext (unique_product (a.witness e) h)
  rw [←he,Link.ratio_follow]

lemma Fits.leg_eq (h : p.Fits b x) (hi : i ∈ p.labels) :
    (leg h.valid i).val = d.a p.anchor i x := by
  obtain ⟨_,he⟩ := h.represents i hi
  exact (germ_eq.mpr ⟨h.root,EventuallyEq.rfl⟩).trans he.symm

lemma Fits.edge_eq (h : p.Fits b x) (hi : i ∈ p.labels) (hj : j ∈ p.labels) :
    p.edge i j (central d x) = d.a i j x := by
  have a := h.open_mem _ hi
  have c := h.open_mem _ hj
  rw [h.valid.ratio i j]
  apply ratio_eq
  · exact (d.source i j x a c).trans (h.read hi).symm
  · exact (d.target i j x a c).trans (h.read hj).symm
  · rw [h.leg_eq hi,h.leg_eq hj]
    exact d.product p.anchor i j x h.anchor_in a c

def slope (p : Patch n m) (i : IX m) (C : Param n m) : Op n :=
  (fderiv ℝ (p.read i) C).comp (ContinuousLinearMap.inr ℝ _ _)

lemma Valid.dRead (h : p.Valid C) (i j : IX m) :
    (derivative (p.edge i j C)).val.comp (fderiv ℝ (p.read i) C) =
      fderiv ℝ (p.read j) C := by
  have e : (p.switch i j).map ∘ p.read i =ᶠ[𝓝 C] p.read j :=
    h.near.mono fun _ hz => hz.change_read i j
  have hc := ((p.switch i j).smooth.differentiableOn (by simp)).differentiableAt
    ((p.switch i j).map.open_source.mem_nhds (h.domain i j))
  rw [h.arrow,derivative_germ]
  exact (fderiv_comp C hc ((h.smooth i).differentiableAt (by simp))).symm.trans e.fderiv_eq

lemma Valid.slope (h : p.Valid C) (i j : IX m) :
    (derivative (p.edge i j C)).val * p.slope i C = p.slope j C := by
  exact congrArg (fun L : Param n m →L[ℝ] Model n =>
    L.comp (ContinuousLinearMap.inr ℝ (Coef n m) (Model n))) (h.dRead i j)

lemma Valid.has_second (h : p.Valid C) (i : IX m) :
    HasFDerivAt (fun v => p.read i (C.1,v)) (p.slope i C) C.2 :=
  ((h.smooth i).differentiableAt (by simp)).hasFDerivAt.comp C.2
    (f := fun y => (C.1,y)) (hasFDerivAt_prodMk_right (𝕜:=ℝ) C.1 C.2)

lemma Valid.slope_sum (h : p.Valid C) : ∑ i, C.1 i * p.slope i C = 1 := by
  have H : HasFDerivAt (fun v => ∑ i, C.1 i (p.read i (C.1,v)))
      (∑ i, C.1 i * p.slope i C) C.2 := by
    exact HasFDerivAt.fun_sum (fun i _ => (C.1 i).hasFDerivAt.comp C.2 (h.has_second i))
  have hC : ContinuousAt (fun v => (C.1,v)) C.2 :=
    continuousAt_const.prodMk continuousAt_id
  have e : id =ᶠ[𝓝 C.2] (fun v => ∑ i, C.1 i (p.read i (C.1,v))) := by
    filter_upwards [hC.eventually h.near] with v hv using hv.mean.symm
  exact (H.congr_of_eventuallyEq e).unique (hasFDerivAt_id _)

lemma Fits.align (h : p.Fits b x) (hi : i ∈ p.labels) (hj : j ∈ p.labels) :
    ((d.M j x)⁻¹).val * p.slope j (central d x) =
    ((d.M i x)⁻¹).val * p.slope i (central d x) := by
  have hM : (d.M j x)⁻¹ * derivative (p.edge i j (central d x)) = (d.M i x)⁻¹ := by
    rw [h.edge_eq hi hj]
    apply mul_right_cancel (b:=d.M i x)
    rw [mul_assoc,d.frame i j x (h.open_mem _ hi) (h.open_mem _ hj),inv_mul_cancel,inv_mul_cancel]
  rw [←h.valid.slope i j,←mul_assoc,←Units.val_mul,hM]

lemma Fits.slope_eq (h : p.Fits b x) (hi : i ∈ p.labels) :
    p.slope i (central d x) = (d.M i x).val := by
  let B := ((d.M i x)⁻¹).val * p.slope i (central d x)
  have e (j : IX m) : (central d x).1 j * p.slope j (central d x) = (d.w x).val j • B := by
    rw [central_fst]
    have ee : ((d.w x).val j • ((d.M j x)⁻¹).val) * p.slope j (central d x) =
        (d.w x).val j • (((d.M j x)⁻¹).val * p.slope j (central d x)) := by
      ext z
      rfl
    rw [ee]
    by_cases hj : (d.w x).val j = 0
    · rw [hj,zero_smul,zero_smul]
    exact congrArg _ (h.align hi (h.at_label hj))
  have u := h.valid.slope_sum
  rw [Finset.sum_congr rfl (fun j _ => e j),← Finset.sum_smul,(d.w x).property.2,one_smul] at u
  have w := congrArg (fun v => (d.M i x).val * v) u
  change (d.M i x).val * (((d.M i x)⁻¹).val * p.slope i (central d x)) = (d.M i x).val * 1 at w
  rwa [←mul_assoc,Units.mul_inv,one_mul,mul_one] at w

end Patch

end Front
end FiniteOrderTools.FiniteGerms
