import Shift

/-!
# Smooth compactly supported isotopies of the two shifts

The paths are defined for all real times and constant off the unit
interval. Both the forward and inverse evaluations are jointly smooth.
-/

noncomputable section
namespace HaefligerThurston.Shifts
open Set
open HaefligerThurston.Rapid
open scoped ContDiff

/-- The time variable is placed among the passive coordinates. -/
private def enter (q : ℝ × Plane) : ℝ × Plane := (q.2.1, q.1, q.2.2)
private def leave (q : ℝ × Plane) : Plane := (q.1,q.2.2)
private def coefficient (q : Plane) := cut q.1 q.2

private lemma enter_smooth : ContDiff ℝ ∞ enter :=
  (contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))

private lemma leave_smooth : ContDiff ℝ ∞ leave :=
  contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)

private lemma coefficient_smooth : ContDiff ℝ ∞ coefficient :=
  (Real.smoothTransition.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)

private lemma coefficient_range (q : Plane) : coefficient q ∈ Icc (0:ℝ) 1 :=
  cut_range q.1 q.2

lemma joint_R : ContDiff ℝ ∞ (fun q : ℝ × Plane => Rpath q.1 • q.2) :=
  leave_smooth.comp ((skew_smooth coefficient_smooth coefficient_range).comp enter_smooth)

lemma joint_R_inv : ContDiff ℝ ∞ (fun q : ℝ × Plane => (Rpath q.1)⁻¹ • q.2) := by
  let e := skewEquiv coefficient coefficient_range
  have he (q : ℝ × Plane) :
      e.symm (enter q) = enter (q.1,(Rpath q.1)⁻¹ • q.2) := by
    apply e.symm_apply_eq.mpr
    change enter q = enter (q.1,Rpath q.1 • (Rpath q.1)⁻¹ • q.2)
    rw [smul_inv_smul]
  have h : ContDiff ℝ ∞ (fun q : ℝ × Plane => leave (e.symm (enter q))) :=
    leave_smooth.comp ((skew_inverse_smooth coefficient_smooth coefficient_range).comp enter_smooth)
  simp only [he] at h
  exact h

lemma joint_T : ContDiff ℝ ∞ (fun q : ℝ × Plane => Tpath q.1 • q.2) :=
  smooth_swap.comp (joint_R.comp (contDiff_fst.prodMk (smooth_swap.comp contDiff_snd)))

lemma joint_T_inv : ContDiff ℝ ∞ (fun q : ℝ × Plane => (Tpath q.1)⁻¹ • q.2) :=
  smooth_swap.comp (joint_R_inv.comp (contDiff_fst.prodMk (smooth_swap.comp contDiff_snd)))

lemma Rpath_inside (t : ℝ) : Inside (Rpath t).val 3 := skew_inside t

lemma Tpath_inside (t : ℝ) : Inside (Tpath t).val 3 := by
  intro p hp
  have hs : 3 < ‖p.swap‖ := by
    simpa only [Prod.norm_def, Prod.fst_swap, Prod.snd_swap, max_comm] using hp
  change ((Rpath t).val p.swap).swap = p
  rw [Rpath_inside t p.swap hs, Prod.swap_swap]

lemma Rpath_const {s t : ℝ} (h : Real.smoothTransition s = Real.smoothTransition t) :
    Rpath s = Rpath t := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := Plane)
  intro p
  rw [Rpath_smul,Rpath_smul,cut,cut,h]

lemma Tpath_const {s t : ℝ} (h : Real.smoothTransition s = Real.smoothTransition t) :
    Tpath s = Tpath t := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := Plane)
  intro p
  rw [Tpath_smul,Tpath_smul,cut,cut,h]

/-- Joint smoothness of both evaluations and one fixed support for all times. -/
structure Isotopy {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : Diff X) (path : ℝ → Diff X) (r : ℝ) : Prop where
  start : ∀ t ≤ 0, path t = 1
  finish : ∀ t ≥ 1, path t = g
  inside : ∀ t, Inside (path t).val r
  forward : ContDiff ℝ ∞ (fun q : ℝ × X => path q.1 • q.2)
  inverse : ContDiff ℝ ∞ (fun q : ℝ × X => (path q.1)⁻¹ • q.2)

theorem R_isotopy : Isotopy R Rpath 3 where
  start _ ht := (Rpath_const ((Real.smoothTransition.zero_of_nonpos ht).trans
      Real.smoothTransition.zero.symm)).trans Rpath_zero
  finish _ ht := Rpath_const ((Real.smoothTransition.one_of_one_le ht).trans
      Real.smoothTransition.one.symm)
  inside := Rpath_inside
  forward := joint_R
  inverse := joint_R_inv

theorem T_isotopy : Isotopy T Tpath 3 where
  start _ ht := (Tpath_const ((Real.smoothTransition.zero_of_nonpos ht).trans
      Real.smoothTransition.zero.symm)).trans Tpath_zero
  finish _ ht := Tpath_const ((Real.smoothTransition.one_of_one_le ht).trans
      Real.smoothTransition.one.symm)
  inside := Tpath_inside
  forward := joint_T
  inverse := joint_T_inv

end HaefligerThurston.Shifts
