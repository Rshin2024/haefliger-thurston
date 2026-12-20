import Uniform.Question
import Mathlib.Topology.Homotopy.Contractible

/-! The codimension-zero endpoint of Question 9.1. Every string is
unique in a fixed degree, while the fat realization retains the weights. -/

noncomputable section
namespace RegularityProfile.Audit
open scoped Topology unitInterval

variable [Regularity]

private theorem arrow_zero (a b : Arrow 0) : a = b := by
  induction a using Quot.ind with
  | mk a =>
    induction b using Quot.ind with
    | mk b =>
      exact Quot.sound (show same a b from
        ⟨Subsingleton.elim _ _, Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _⟩)

private theorem germ_zero {k : ℕ} (a b : GermNerve 0 k) : a = b :=
  Subtype.ext (Prod.ext (Subsingleton.elim _ _) (funext fun _ => funext fun _ => arrow_zero _ _))

private def germ_const (k : ℕ) : GermNerve 0 k :=
  ⟨(fun _ => 0, fun _ _ => identity 0), fun _ _ => ⟨rfl, rfl⟩,
    fun _ => rfl, fun _ _ _ => (origin 0).property.2.2 0 0 0⟩

private def zeroPiece (z : Pieces (LinearNerve 0)) : BGamma 0 :=
  Quot.mk _ ⟨z.1,z.2.1,germ_const z.1⟩

private theorem zeroPiece_compat (a b : Pieces (LinearNerve 0))
    (e : Face (linearFace 0) a b) : zeroPiece a = zeroPiece b := by
  cases e with
  | glue i t p => exact Quot.sound (.glue i t (germ_const _))

private def backZero : C(BGL 0, BGamma 0) where
  toFun := Quot.lift zeroPiece zeroPiece_compat
  continuous_toFun := continuous_quot_lift zeroPiece_compat (by
    apply continuous_sigma_iff.mpr
    intro k
    exact (continuous_quot_mk (r:=Face (germFace 0))).comp
      ((continuous_sigmaMk («σ»:=fun j => Δ j × GermNerve 0 j) (i:=k)).comp
        (continuous_fst.prodMk (show Continuous (fun _ : Δ k × LinearNerve 0 k => germ_const k) from continuous_const))))

private theorem back_zero_normal (z : BGamma 0) : backZero (normal 0 z) = z := by
  induction z using Quot.ind with
  | mk z => exact congrArg (fun p : GermNerve 0 z.1 => Quot.mk (Face (germFace 0))
      ⟨z.1,z.2.1,p⟩) (germ_zero (germ_const _) _)

private theorem normal_back_zero (z : BGL 0) : normal 0 (backZero z) = z := by
  induction z using Quot.ind with
  | mk z => exact congrArg (fun p : LinearNerve 0 z.1 => Quot.mk (Face (linearFace 0))
      ⟨z.1,z.2.1,p⟩) (show differentiate (germ_const _) = z.2.2 from
        Subtype.ext (funext fun _ => funext fun _ => ContinuousLinearMap.ext fun _ =>
          Subsingleton.elim _ _))

private def tail (s : I) (x : Framed 0) : C(I,BGL 0) :=
  ⟨fun t => x.val.2 (max s t), x.val.2.continuous.comp (continuous_const.max continuous_id)⟩

private def shrink (u : I × Framed 0) : Framed 0 :=
  ⟨(backZero (u.2.val.2 u.1), tail u.1 u.2), by
    change u.2.val.2 (max u.1 0) = _
    rw [max_eq_left (show (0 : I) ≤ u.1 from bot_le), normal_back_zero], by
    change u.2.val.2 (max u.1 1) = _
    rw [max_eq_right (show u.1 ≤ (1 : I) from le_top)]
    exact u.2.property.2⟩

private theorem continuous_shrink : Continuous shrink := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact backZero.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).snd.eval continuous_fst)
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_subtype_val.comp continuous_fst.snd).snd.eval
      (continuous_fst.fst.max continuous_snd)

private theorem shrink_zero (x : Framed 0) : shrink (0,x) = x := by
  refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
  · change backZero (x.val.2 0) = x.val.1
    rw [x.property.1, back_zero_normal]
  · change x.val.2 (max 0 t) = x.val.2 t
    rw [max_eq_right (show (0 : I) ≤ t from bot_le)]

private theorem shrink_one (x : Framed 0) : shrink (1,x) = basepoint 0 := by
  refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
  · change backZero (x.val.2 1) = (basepoint 0).val.1
    rw [x.property.2]
    exact (congrArg backZero (basepoint 0).property.1).trans (back_zero_normal _)
  · change x.val.2 (max 1 t) = vertex 0
    rw [max_eq_left (show t ≤ (1 : I) from le_top)]
    exact x.property.2

/-- At codimension zero the derivative path fiber contracts by advancing
the start of a path, including for the fat classifying space. -/
theorem framed_zero_contractible : ContractibleSpace (Framed 0) := by
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨basepoint 0, ⟨⟨shrink,continuous_shrink⟩, shrink_zero, shrink_one⟩⟩

theorem through_zero (x : Framed 0) (i : ℕ) (hi : i ≤ 2*0) :
    Subsingleton (π_ i (Framed 0) x) := by
  have hz : i = 0 := Nat.eq_zero_of_le_zero hi
  subst i
  let : ContractibleSpace (Framed 0) := framed_zero_contractible
  exact (HomotopyGroup.pi0EquivZerothHomotopy (X := Framed 0) (x := x)).subsingleton_congr.mpr
    inferInstance

end RegularityProfile.Audit
