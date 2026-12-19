import ThinGLRealize

/-!
# Positive-determinant linear changes on the whole narrow factor

The physical norm is arbitrary. Both operator bounds are at the
original proper weight, with no additional hypotheses about a
particular choice of decompositions or singular vectors.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Set Placement.Linear

variable {I J D P : Type} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {M : I → D ≃L[ℝ] D} {p : ℕ}

structure Oriented (a : Weight I) (M : I → D ≃L[ℝ] D) : Prop where
  positive : ∀ i, 0 < LinearMap.det (M i).toLinearEquiv.toLinearMap
  direct : Moderate a.val (fun i => ‖(M i).toContinuousLinearMap‖)
  inverse : Moderate a.val (fun i => ‖(M i).symm.toContinuousLinearMap‖)

namespace Rows

def inBasis (e : D ≃L[ℝ] Vec J) (M : I → D ≃L[ℝ] D) (i : I) : Operator J :=
  e.toLinearEquiv.conj (M i).toLinearEquiv.toLinearMap

omit [Fintype J] [DecidableEq J] in
lemma inBasis_apply (e : D ≃L[ℝ] Vec J) (M : I → D ≃L[ℝ] D) (i : I) (x : Vec J) :
    inBasis e M i x = e (M i (e.symm x)) := rfl

omit [DecidableEq J] in
lemma norm_bound (e : D ≃L[ℝ] Vec J) (m : D ≃L[ℝ] D) (x : Vec J) :
    ‖e (m (e.symm x))‖ ≤
      (‖e.toContinuousLinearMap‖ * ‖m.toContinuousLinearMap‖ *
        ‖e.symm.toContinuousLinearMap‖) * ‖x‖ := by
  simp only [mul_assoc]
  apply (e.toContinuousLinearMap.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (m.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (e.symm.toContinuousLinearMap.le_opNorm x) (norm_nonneg _))

omit [DecidableEq J] in
theorem coordinates (e : D ≃L[ℝ] Vec J) (h : Oriented a M) : Controlled a (inBasis e M) := by
  have c := Moderate.const a.val (norm_nonneg e.toContinuousLinearMap)
  have d := Moderate.const a.val (norm_nonneg e.symm.toContinuousLinearMap)
  refine ⟨?_,⟨_,(c.mul h.direct).mul d,fun i x => norm_bound e (M i) x⟩,
    ⟨_,(c.mul h.inverse).mul d,?_⟩⟩
  · intro i
    exact (h.positive i).trans_eq (LinearMap.det_conj _ e.toLinearEquiv).symm
  intro i x
  have k := norm_bound e (M i).symm (inBasis e M i x)
  rw [inBasis_apply,e.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
    e.apply_symm_apply] at k
  exact k

end Rows

def linearFrame (M : I → D ≃L[ℝ] D) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (i : I) : Spatial (D × P) where
  perm := (M i).toEquiv.prodCongr (Equiv.refl P)
  smooth := ((M i).contDiff.comp contDiff_fst).prodMk contDiff_snd
  inverse := ((M i).symm.contDiff.comp contDiff_fst).prodMk contDiff_snd

lemma linearFrame_apply (M : I → D ≃L[ℝ] D) (i : I) (z : D × P) :
    (linearFrame M P i).perm z = (M i z.1,z.2) := rfl

namespace Oriented

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]
  {Y : Type} [AddCommGroup Y] {Z : Assembly.Complex Y}

theorem stable (h : Oriented a M) (low : ∀ b : Weight I, Lower b D P (p+1)) :
    Stable a (p+1) (linearFrame M P) := by
  let e : D ≃L[ℝ] Rows.Vec (Fin (Module.finrank ℝ D)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Rows.Vec])
  obtain ⟨φ,hφ,hg⟩ := Rows.realize e (Rows.generate (Rows.coordinates e h)) low
  apply hφ.congr
  intro i z
  rw [hg,Rows.inBasis_apply,e.symm_apply_apply,e.symm_apply_apply]
  rfl

theorem stable_two (h : Oriented a M) (P : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Stable a 2 (linearFrame M P) := h.stable (fun b => below_two b D P)

theorem placed (h : Oriented a M) (low : ∀ b : Weight I, Lower b D P (p+1))
    (K : Assembly.Packing (slots a D P) Z (p+1))
    (x y : (slots a D P).Q.cycles (p+1))
    (e : ∀ i, y.val i = (linearFrame M P i).ordinaryMap.linear (x.val i)) :
    K.value ((slots a D P).Q.cls (p+1) y) = K.value ((slots a D P).Q.cls (p+1) x) :=
  (h.stable low).placed_cycles K x y e

theorem placed_two (h : Oriented a M)
    (K : Assembly.Packing (slots a D P) Z 2) (x y : (slots a D P).Q.cycles 2)
    (e : ∀ i, y.val i = (linearFrame M P i).ordinaryMap.linear (x.val i)) :
    K.value ((slots a D P).Q.cls 2 y) = K.value ((slots a D P).Q.cls 2 x) :=
  (h.stable_two P).placed_cycles K x y e

end Oriented
end HaefligerThurston.ThinArray.Internal
