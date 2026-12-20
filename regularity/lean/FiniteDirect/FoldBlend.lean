import FiniteDirect.Order
import FiniteDirect.FoldWall

/-! A smooth deformation of each simplex depending on space.
Its spatial derivative is small even though the staircases in the
parameter variables may be steep. -/
noncomputable section
namespace FiniteTransport.Box.Fold
open scoped ContDiff Topology unitInterval
open Filter Set

variable {N k n : ℕ} {r : Fin n} {lo hi ε : ℝ}
    (W : Walls N r lo hi) (S : Stair N ε)

def blend (t : Parameters k) (u : ℝ) (x : E n) : Parameters k :=
  t + u • ∑ a, W.gate a x • (S.raw a t - t)

lemma blend_smooth {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {t : Z → Parameters k} {u : Z → ℝ} {x : Z → E n}
    (ht : ContDiff ℝ ∞ t) (hu : ContDiff ℝ ∞ u) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun z => blend W S (t z) (u z) (x z)) := by
  unfold blend
  refine ht.add ?_
  have h : ContDiff ℝ ∞ (fun z => ∑ a, W.gate a (x z) • (S.raw a (t z) - t z)) := by
    apply ContDiff.sum
    intro a _
    exact ((W.smooth a).comp hx).smul (((S.raw_smooth a).comp ht).sub ht)
  exact hu.smul h

lemma blend_mem (t : Δ k) (u : I) (x : E n) :
    blend W S t.val u.val x ∈ stdSimplex ℝ (Fin (k+1)) := by
  rw [blend]
  by_cases he : ∃ a, W.gate a x ≠ 0
  · obtain ⟨a,ha⟩ := he
    rw [W.gate_sum a ha, smul_smul]
    let c := u.val * W.gate a x
    have hp : 0 ≤ c := mul_nonneg u.property.1 (W.range a x).1
    have hb : c ≤ 1 := (mul_le_of_le_one_left (W.range a x).1 u.property.2).trans
      (W.range a x).2
    have hm := convex_stdSimplex ℝ _ t.property (S.twist a t).property
      (sub_nonneg.mpr hb) hp (sub_add_cancel _ _)
    have hq : (1-c) • t.val + c • (S.twist a t).val = t.val + c • (S.raw a t.val - t.val) := by
      rw [sub_smul,one_smul,smul_sub,sub_add_eq_add_sub,add_sub_assoc]
      rfl
    rwa [hq] at hm
  have hz (a : Fin N) : W.gate a x = 0 := by
    by_contra h
    exact he ⟨a,h⟩
  simp only [hz,zero_smul,Finset.sum_const_zero,smul_zero,add_zero]
  exact t.property

def bend (t : Δ k) (u : I) (x : E n) : Δ k :=
  ⟨blend W S t.val u.val x,blend_mem W S t u x⟩

lemma bend_zero (t : Δ k) (x : E n) : bend W S t 0 x = t := by
  apply Subtype.ext
  change t.val + (0:ℝ) • _ = _
  rw [zero_smul,add_zero]

lemma bend_full (a : Fin N) (x : E n) (h : W.gate a x = 1) (t : Δ k) :
    bend W S t 1 x = S.twist a t := by
  apply Subtype.ext
  change blend W S t.val (1:ℝ) x = S.raw a t.val
  rw [blend,W.gate_sum a (h.trans_ne one_ne_zero),h,one_smul,one_smul,add_sub_cancel]

lemma bend_insert (t : Δ k) (i : Fin (k+2)) (u : I) (x : E n) :
    bend W S (stdSimplex.map i.succAbove t) u x =
      stdSimplex.map i.succAbove (bend W S t u x) := by
  let A := FunOnFinite.linearMap ℝ ℝ i.succAbove
  have he (a : Fin N) : S.raw a (A t.val) = A (S.raw a t.val) :=
    congrArg Subtype.val (S.twist_insert a t i)
  apply Subtype.ext
  change blend W S (A t.val) u.val x = A (blend W S t.val u.val x)
  simp only [blend,he,map_add,map_smul,map_sum,map_sub]

lemma spatial_bound (hε : 0 < ε) (t : Δ k) (u : I) (x : E n) :
    ‖fderiv ℝ (blend W S t.val u.val) x‖ ≤
      (∑ a, ‖fderiv ℝ (W.gate a) x‖) * (2*ε) := by
  let v (a : Fin N) := S.raw a t.val - t.val
  let L (a : Fin N) := (fderiv ℝ (W.gate a) x).smulRight (v a)
  have hs : HasFDerivAt (fun y => ∑ a, W.gate a y • v a) (∑ a, L a) x :=
    HasFDerivAt.fun_sum fun a _ =>
      ((W.smooth a).differentiable (by simp) x).hasFDerivAt.smul_const (v a)
  have hh : HasFDerivAt (blend W S t.val u.val) (u.val • ∑ a, L a) x :=
    (hs.const_smul u.val).const_add t.val
  rw [hh.fderiv,norm_smul,Real.norm_of_nonneg u.property.1,Finset.sum_mul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) u.property.2)
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro a _
  rw [show L a = (fderiv ℝ (W.gate a) x).smulRight (v a) from rfl,
    ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul_of_nonneg_left (S.twist_close hε a t).le (norm_nonneg _)

end FiniteTransport.Box.Fold
