import FiniteDirect.RecoverySheetCore

/-! At the ideal coefficients, the boundary value and the entire first
vertical differential are fixed for all interpolation parameters. -/

noncomputable section
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Fin (k+2) → Cell n k} {d : FramedCover n m (Disk k)} {b : Buffer d}


theorem mixed_value (t : DiskTrace u d b) (x : Edge k) :
    (∑ i, (central d x.val).1 i (t.φ i (x.val.val,0))) = (central d x.val).2 := by
  rw [central_snd]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x.val ∈ b.L i
  · exact congrArg ((central d x.val).1 i) (t.value i x h)
  rw [b.permitted_center x.val i h]
  rfl

theorem mixed_derivative (t : DiskTrace u d b) (x : Edge k) :
    HasFDerivAt (fun z => ∑ i, (central d x.val).1 i (t.φ i (x.val.val,z)))
      (ContinuousLinearMap.id ℝ (Model n)) 0 := by
  let H := fun i => (fun z => t.φ i (x.val.val,z))
  let L := fun i => ((central d x.val).1 i).comp (fderiv ℝ (H i) 0)
  have hs (i : IX m) : L i = (d.w x.val).val i • (ContinuousLinearMap.id ℝ (Model n)) := by
    unfold L H
    rw [central_fst]
    by_cases h : (d.w x.val).val i = 0
    · ext z
      simp [h]
    have e : fderiv ℝ (fun z => t.φ i (x.val.val,z)) 0 = (d.M i x.val).val :=
      t.frame i x (b.has x.val i h)
    rw [e]
    change ((d.w x.val).val i • ((d.M i x.val)⁻¹).val) * (d.M i x.val).val = _
    rw [smul_mul_assoc,Units.inv_mul]
    rfl
  have he : (∑ i, L i) = ContinuousLinearMap.id ℝ (Model n) := by
    rw [Finset.sum_congr rfl (fun i _ => hs i), ← Finset.sum_smul,
      (d.w x.val).property.2, one_smul]
  rw [← he]
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have hd : ContDiff ℝ FiniteDirect.order (H i) :=
    (t.smooth i).comp (f := fun z => (x.val.val,z)) (contDiff_const.prodMk contDiff_id)
  exact ((central d x.val).1 i).hasFDerivAt.comp 0
    ((hd.differentiable (by simp)) 0).hasFDerivAt

theorem core_ideal (t : DiskTrace u d b) (x : Edge k) (s : ℝ) :
    core t x.val.val (central d x.val) s 0 = central d x.val ∧
    fderiv ℝ (core t x.val.val (central d x.val) s) 0 = vert n m := by
  constructor
  · rw [core, mixed_value t x, add_zero, ← add_smul, sub_add_cancel, one_smul]
  · have hd := ((((hasFDerivAt_id (𝕜 := ℝ) (0 : Model n)).const_add
      (central d x.val).2).const_smul (1-s)).add ((mixed_derivative t x).const_smul s))
    rw [← add_smul, sub_add_cancel, one_smul] at hd
    have hc := hasFDerivAt_const (𝕜 := ℝ) (central d x.val).1 (0 : Model n)
    exact (hc.prodMk hd).fderiv

end FiniteDirect.Recovery
