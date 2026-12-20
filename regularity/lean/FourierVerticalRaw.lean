import FourierVerticalSmall
/-!
# Evaluation on arbitrary rewrapped representatives before normalization at the last vertex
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

variable [Nonempty ι]

lemma execute_value (hf : Fits X f) (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n)
    (t : Point m) :
    (u.execute i hf v w).val t =
      u.g i (bary v t) * ((changePlot u.link hf).val (bary w t) *
        ((changePlot u.link hf).val (w (Fin.last m)))⁻¹) * (u.g i (v (Fin.last m)))⁻¹ := by
  have e := (developed u.link (hf.pull w)).unique ((developed u.link hf).pull w)
  rw [execute,apply_value,e,FiniteSlot.Plot.pull_apply]

lemma execute_raw {p q : Point n→Equiv.Perm (Space ι)} (hf : Fits X f) (b : Patched X δ f)
    (d : ∀ t z, ‖p t z-z‖≤δ)
    (a : ∀ t, f.val t=p t*(p (AffinePlot.last n))⁻¹)
    (m' : ∀ t z, q t z-z=p t (Graph.Sheet.change Y.anchor X.anchor z)-
      Graph.Sheet.change Y.anchor X.anchor z)
    (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) (t : Point m) :
    (u.execute i hf v w).val t =
      (u.g i (bary v t)*q (bary w t)) * (u.g i (v (Fin.last m))*q (w (Fin.last m)))⁻¹ := by
  have e := (developed u.link hf).raw u.link hf b d a m'
  simp only [execute_value,e,mul_inv_rev,inv_inv,←mul_assoc,inv_mul_cancel_right]

end Actor

end HaefligerThurston.Fourier.Vertical
