import FourierVerticalAnchor
/-!
# The parameter-dependent left action on developed plots and all restrictions
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open FiniteSlot
variable {f g : FinPlot ι n} {X Y Z : Stage ι I}

namespace Actor
variable {v : Fin (m+1)→Point r} {w : Fin (m+1)→Point n}
    (u : Actor a X Y r) (i : I)

def combine (v : Fin (m+1)→Point r) (y : FinPlot ι m) (s : Point m) :=
  u.g i (bary v s) * y.val s * (u.g i (AffinePlot.last r))⁻¹

lemma combine_valid (v : Fin (m+1)→Point r) (y : FinPlot ι m) : Valid (u.combine i v y) := by
  have h := (((u.regular.valid i).pull v).mul (u.base_valid i m)).mul (push_valid y.valid (u.L i))
  convert h.mul (u.base_valid i m).inv using 1
  funext s
  apply Equiv.ext
  intro z
  change _ = u.g i (bary v s) ((u.g i (AffinePlot.last r)).symm
    (u.g i (AffinePlot.last r) ((u.L i).symm (u.L i (y.val s
      ((u.L i).symm (u.L i ((u.g i (AffinePlot.last r)).symm z))))))))
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rfl

def applyTo (v : Fin (m+1)→Point r) (y : FinPlot ι m) :=
  FiniteSlot.Plot.normalize _ (u.combine_valid i v y)

lemma apply_value (v : Fin (m+1)→Point r) (y : FinPlot ι m) (s : Point m) :
    (u.applyTo i v y).val s=u.g i (bary v s)*y.val s*(u.g i (v (Fin.last m)))⁻¹ := by
  simp only [applyTo,FiniteSlot.Plot.normalize,combine,AffinePlot.last,bary_corner,
    show y.val (corner (Fin.last m))=1 from y.based,mul_one,mul_inv_rev,inv_inv,
    ←mul_assoc,inv_mul_cancel_right]

lemma apply_pull (v : Fin (m+1)→Point r) (y : FinPlot ι m) (a : Fin (n+1)→Point m) :
    (u.applyTo i v y).pull a=u.applyTo i (fun j => bary v (a j)) (y.pull a) := by
  apply FiniteSlot.Plot.ext
  intro s
  simp only [FiniteSlot.Plot.pull_apply,u.apply_value,bary_comp,mul_inv_rev,inv_inv,
    ←mul_assoc,inv_mul_cancel_right]

lemma apply_travel (v : Fin (m+1)→Point r) (y : FinPlot ι m) (s t : Point m) (z : Space ι) :
    travel (u.applyTo i v y).val s t z=
      u.g i (bary v s) (travel y.val s t ((u.g i (bary v t)).symm z)) := by
  rw [travel,u.apply_value,u.apply_value]
  change _=((u.g i (bary v s)*y.val s)*(u.g i (bary v t)*y.val t)⁻¹) z
  change ((u.g i (bary v s)*y.val s*(u.g i (v (Fin.last m)))⁻¹)*
    (u.g i (bary v t)*y.val t*(u.g i (v (Fin.last m)))⁻¹)⁻¹) z=_
  rw [mul_inv_rev,←mul_assoc,mul_inv_cancel_right]

variable [Nonempty ι]

def execute (hf : Fits X f) (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) : FinPlot ι m :=
  u.applyTo i v (changePlot u.link (hf.pull w))

lemma execute_pull (hf : Fits X f) (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n)
    (a : Fin (k+1)→Point m) :
    (u.execute i hf v w).pull a=u.execute i hf (fun j => bary v (a j)) (fun j => bary w (a j)) := by
  rw [execute,execute,apply_pull]
  apply congrArg (u.applyTo i _)
  have h := (developed u.link (hf.pull w)).pull a
  rw [FiniteSlot.Plot.pull_comp] at h
  exact h.unique (developed ..)

end Actor

end HaefligerThurston.Fourier.Vertical
