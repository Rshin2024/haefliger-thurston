import FiniteDirect.CylinderSheetCore

/-! At the ideal coefficients, both ends have the prescribed chart values
and identity vertical differential for every interpolation parameter. -/

noncomputable section
namespace FiniteDirect.Recovery.Cylinder

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Family n k} {d : FramedCover n m (X k)} {b : Buffer d}

theorem mixed_value (t : Lift u d b) (c : Bool) (x : Edge k) :
    (∑ i, (central d (inc c x)).1 i (t.φ i ((coord (inc c x)),0))) = (central d (inc c x)).2 := by
  rw [central_snd]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (inc c x) ∈ b.L i
  · exact congrArg ((central d (inc c x)).1 i) (t.value c i x h)
  rw [b.permitted_center (inc c x) i h]
  rfl

theorem mixed_derivative (t : Lift u d b) (c : Bool) (x : Edge k) :
    HasFDerivAt (fun z => ∑ i, (central d (inc c x)).1 i (t.φ i ((coord (inc c x)),z)))
      (ContinuousLinearMap.id ℝ (Model n)) 0 := by
  let H := fun i => (fun z => t.φ i ((coord (inc c x)),z))
  let L := fun i => ((central d (inc c x)).1 i).comp (fderiv ℝ (H i) 0)
  have hs (i : IX m) : L i = (d.w (inc c x)).val i • (ContinuousLinearMap.id ℝ (Model n)) := by
    unfold L H
    rw [central_fst]
    by_cases h : (d.w (inc c x)).val i = 0
    · ext z
      simp [h]
    have e : fderiv ℝ (fun z => t.φ i ((coord (inc c x)),z)) 0 = (d.M i (inc c x)).val :=
      t.frame c i x (b.has (inc c x) i h)
    rw [e]
    change ((d.w (inc c x)).val i • ((d.M i (inc c x))⁻¹).val) * (d.M i (inc c x)).val = _
    rw [smul_mul_assoc,Units.inv_mul]
    rfl
  have he : (∑ i, L i) = ContinuousLinearMap.id ℝ (Model n) := by
    rw [Finset.sum_congr rfl (fun i _ => hs i), ← Finset.sum_smul,
      (d.w (inc c x)).property.2, one_smul]
  rw [← he]
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have hd : ContDiff ℝ FiniteDirect.order (H i) :=
    (t.smooth i).comp (f := fun z => ((coord (inc c x)),z)) (contDiff_const.prodMk contDiff_id)
  exact ((central d (inc c x)).1 i).hasFDerivAt.comp 0
    ((hd.differentiable (by simp)) 0).hasFDerivAt

theorem core_ideal (t : Lift u d b) (c : Bool) (x : Edge k) (s : ℝ) :
    core t (coord (inc c x)) (central d (inc c x)) s 0 = central d (inc c x) ∧
    fderiv ℝ (core t (coord (inc c x)) (central d (inc c x)) s) 0 = vert n m := by
  constructor
  · rw [core, mixed_value t c x, add_zero, ← add_smul, sub_add_cancel, one_smul]
  · have hd := ((((hasFDerivAt_id (𝕜 := ℝ) (0 : Model n)).const_add
      (central d (inc c x)).2).const_smul (1-s)).add ((mixed_derivative t c x).const_smul s))
    rw [← add_smul, sub_add_cancel, one_smul] at hd
    have hc := hasFDerivAt_const (𝕜 := ℝ) (central d (inc c x)).1 (0 : Model n)
    exact (hc.prodMk hd).fderiv

end FiniteDirect.Recovery.Cylinder
