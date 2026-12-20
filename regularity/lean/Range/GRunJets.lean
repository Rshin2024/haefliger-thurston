import Range.GData

/-! # Spatial derivatives of the chart motion on a single piece -/
noncomputable section
namespace HTRange.Geo
open FiniteTransport Critical.Component
open scoped ContDiff

variable {n h m r : ℕ} {K : Set (E n)}
    {F : Field r h K} {P : Pieces m K} {D : Collar F P}

private lemma point_jets {b : Δ h → E n} (hb : Continuous b) :
    Jets r (fun t => fun _ : E n => b t) := by
  refine ⟨fun _ => contDiff_const,?_⟩
  intro j _
  unfold Critical.Component.Joint
  cases j with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ (E n) (E n)).symm.continuous.comp
      (hb.comp continuous_fst)
  | succ j =>
    simp only [iteratedFDeriv_succ_const,Pi.zero_apply]
    exact continuous_const

namespace Motion

theorem run_jets (B : Motion D) (i : Fin m) : Jets r (B.run i) := by
  have hc : Jets r (fun _ : Δ h => fun _ : E n => P.c i) := Jets.const contDiff_const
  have hd : Jets r (fun _ : Δ h => (id : E n → E n)) := Jets.const contDiff_id
  have left := (F.jets.sub (F.jets.comp hc)).smul
    ((continuous_const (y := (1:ℝ))).sub B.cv)
  have right := ((hd.sub hc).smul (D.cont i)).smul B.cv
  exact (point_jets (B.cont i)).add ((left.add right).smul B.cs)

/-- The moving center and the center value of the original chart have
zero spatial derivative. -/
theorem run_fderiv (B : Motion D) (hr : 1 ≤ r) (i : Fin m) (t : Δ h) (x : E n) :
    fderiv ℝ (B.run i t) x = B.s t •
      ((1-B.v t) • fderiv ℝ (F.f t) x +
        B.v t • D.lam t i • ContinuousLinearMap.id ℝ (E n)) := by
  have hf := (F.jets.regular t).differentiable
    (by exact_mod_cast (show r ≠ 0 by omega)) x
  have left := (hf.hasFDerivAt.sub_const (F.f t (P.c i))).const_smul (1-B.v t)
  have right := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (P.c i)).const_smul
    (D.lam t i)).const_smul (B.v t)
  exact (((left.add right).const_smul (B.s t)).const_add (B.b t i)).fderiv

/-- At full interpolation only the positive similarity contributes.
At all earlier times the original chart has positive scalar derivative. -/
theorem run_scalar (B : Motion D) (hr : 1 ≤ r) (i : Fin m) (t : Δ h)
    (x : E n) (hx : x ∈ K) : ∃ a : ℝ, 0 < a ∧
    fderiv ℝ (B.run i t) x = a • ContinuousLinearMap.id ℝ (E n) := by
  have hs := (B.hs t).1
  have hlam : 0 < D.lam t i := (mul_pos (by norm_num : (0:ℝ) < 4) D.pos).trans (D.lower t i)
  rw [B.run_fderiv hr]
  rcases (B.hv t).2.eq_or_lt with h|h
  · refine ⟨B.s t * D.lam t i,mul_pos hs hlam,?_⟩
    apply ContinuousLinearMap.ext
    intro z
    simp only [smul_apply,add_apply,h,sub_self,
      zero_smul,zero_add,one_smul,mul_smul]
  obtain ⟨a,ha,he⟩ := D.positive t (B.core t h) x hx
  refine ⟨B.s t * ((1-B.v t)*a + B.v t * D.lam t i),mul_pos hs
    (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha)
      (mul_nonneg (B.hv t).1 hlam.le)),?_⟩
  rw [he]
  apply ContinuousLinearMap.ext
  intro z
  simp only [smul_apply,add_apply,mul_smul,add_smul]

theorem run_flat (B : Motion D) (hr : 1 ≤ r) (i : Fin m) (t : Δ h)
    (x y : E n) (hxy : segment ℝ x y ⊆ K) :
    fderiv ℝ (B.run i t) y = fderiv ℝ (B.run i t) x := by
  rw [B.run_fderiv hr,B.run_fderiv hr,F.flat t x y hxy]

theorem run_rim (B : Motion D) (i : Fin m) (t : Δ h) (ht : t ∈ rim h) (x : E n) :
    B.run i t x = F.f t x := by
  obtain ⟨hv,hs⟩ := B.edge t ht
  rw [run,B.zero t hv i,hv,hs,sub_zero,one_smul,zero_smul,add_zero,one_smul,
    add_sub_cancel]

end Motion
end HTRange.Geo
