import ReceiptRead

/-! Equality at a common cycle, even if the chosen directions and
the ambient stages have changed. -/
noncomputable section
namespace HaefligerThurston.Receipt
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped Classical ContDiff RealInnerProductSpace
open Smooth Fourier Fourier.Slot Fourier.Vertical Motion
open Placement.Linear (ordinary linearMap changed slots family readSlots)
variable {ι I F : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y : Stage ι I} {q q' : Charts I (Space ι) F}
  {a : Weight I} {n p r : ℕ} {u : X.allowed}
open ThinArray.Slit
variable {e : Space ι ≃L[ℝ] ℝ × F} {v : Y.allowed}

open Placement.Linear.Model

omit [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℝ F] in
lemma transition (s : Positive q e) (t : Positive q' e) (a : Weight I) :
    Oriented a (fun i => (q.frame i).symm.trans (q'.frame i)) := by
  have h : 0 < det (ContinuousLinearEquiv.refl ℝ (Space ι)) := by
    change 0 < LinearMap.det (LinearMap.id (R:=ℝ) (M:=Space ι))
    rw [LinearMap.det_id]
    exact zero_lt_one
  have g : ‖(ContinuousLinearEquiv.refl ℝ (Space ι)).toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    exact fun x => le_of_eq (one_mul _).symm
  exact oriented s t (L:=fun _ => ContinuousLinearEquiv.refl ℝ _) (fun _ => h)
    zero_le_one (fun _ => ⟨g,g⟩) a

omit [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℝ F] in
lemma transit (l r : Space ι ≃L[ℝ] ℝ × F) (z : (ordinary (Space ι)).A) :
    (linearMap r).linear z =
      (linearMap (l.symm.trans r)).linear ((linearMap l).linear z) := by
  apply on_gen (g:=(linearMap (l.symm.trans r)).linear.comp (linearMap l).linear)
  intro n x
  simp only [AddMonoidHom.comp_apply,Map.linear_gen]
  apply congrArg (gen (M:=ordinary (ℝ × F)))
  apply AffinePlot.Plot.ext
  intro t
  apply Subtype.ext
  apply Equiv.ext
  intro y
  change r (Rapid.act (x.val t) (r.symm y)) =
    r (l.symm (l (Rapid.act (x.val t) (l.symm (l (r.symm y))))))
  rw [l.symm_apply_apply,l.symm_apply_apply]

theorem agreement (h : Aligned q u.val.axis) (k : Aligned q' v.val.axis)
    (s : Positive q e) (t : Positive q' e)
    (strip : ∀ b : Weight I, Lower b ℝ F (p+1))
    (thin : Family.Low I F (p+1))
    (x : (X.directionSlots a u).Q.cycles (p+1)) (y : (Y.directionSlots a v).Q.cycles (p+1))
    (d : x.val = y.val) :
    (read a k).map (p+1) ((Y.directionSlots a v).Q.cls _ y) =
      (read a h).map (p+1) ((X.directionSlots a u).Q.cls _ x) := by
  apply Comparison.directions (transition s t a) strip thin
  intro i
  change pointwise q' y.val i = (linearMap _).linear (pointwise q x.val i)
  rw [d,pointwise_val,pointwise_val,transit (q.frame i) (q'.frame i)]

end HaefligerThurston.Receipt
