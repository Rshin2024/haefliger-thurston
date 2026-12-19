import ValueNormal

/-! Read a narrow family in a fixed, possibly nonorthogonal
coordinate system. The constant from Riesz only changes the radius. -/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Smooth Motion ThinArray Fourier.Vertical
open Placement.Linear (ordinary changed linearMap slots family)
open Placement.Linear.Model
open AffinePlot (Plot)
open Filter Real
open scoped Classical RealInnerProductSpace
variable {ι I F : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {n p : ℕ} {a : Weight I} {X : Stage ι I}
  (e : Space ι ≃L[ℝ] ℝ × F)

variable {d : X.allowed} {w : Witness a}

omit [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℝ F] in
lemma fixed_strip (b : Points e d) {v : I → Plot (ℝ × F) n} (k : PlotOver w v) :
    Strip d w (fun i => changed e.symm (v i)) := by
  obtain ⟨A,a,p⟩ := b
  obtain ⟨R,r,f⟩ := k.supports
  let C := max ‖e.symm.toContinuousLinearMap‖ A
  refine ⟨C*R,mul_nonneg (a.trans (le_max_right ..)) r,Eventually.of_forall ?_⟩
  intro i t z l
  have u : e z ∈ box ℝ F (w.val i) R := by
    by_contra h
    apply l
    change e.symm ((v i).val t • e z)=z
    rw [show (v i).val t • e z=e z from f i t _ h,e.symm_apply_apply]
  rw [box_iff] at u
  have hz : ‖e z‖ ≤ R := by
    rw [Prod.norm_def]
    exact max_le (u.1.trans (mul_le_of_le_one_left r
      (exp_le_one_iff.mpr (neg_nonpos.mpr (w.nonneg i))))) u.2
  constructor
  · have y := e.symm.toContinuousLinearMap.le_of_opNorm_le
      (show ‖e.symm.toContinuousLinearMap‖ ≤ C from le_max_left ..) (e z)
    exact (congrArg norm (e.symm_apply_apply z).symm).le.trans
      (y.trans (mul_le_mul_of_nonneg_left hz (a.trans (le_max_right ..))))
  refine (p i z).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (le_max_right ..) u.1 (norm_nonneg _) (a.trans (le_max_right ..))

omit [FiniteDimensional ℝ F] in
lemma fixed_admit (h : X.reserved=∅) (b : Points e d) (v : Simplex a ℝ F n) :
    ∃ x : X.Entry a n, (X.directionTest a d).active.fits x ∧ ∀ i,
      FiniteSlot.ofCompact (changed e.symm (v.val i))=x.slot i := by
  obtain ⟨w,k⟩ := v.property
  let q := uniform e I
  exact admitted h (Placement.Linear.Initial.varying_change (fun _ => e.symm)
    k.smooth (Receipt.moderate q w _ q.back) (Receipt.moderate q w _ q.out)
    (Eventually.of_forall (fun _ => le_rfl))) (fixed_strip e b k)

end HaefligerThurston.Fourier.Root
