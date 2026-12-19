import DevelopmentNatural

/-! A degree-r actor in a common Euclidean chart. The rightmost
factor is fixed over all parameters of the input cell. -/
noncomputable section
namespace HaefligerThurston.Development.Finite
open Smooth Fourier Fourier.Vertical AffinePlot
open Refinement Refinement.Tuples
open scoped Classical Diagram
open Placement.Linear.Model
variable {ι I J : Type} [Fintype ι] {n m r : ℕ}
    {X Y : Stage ι I} {Z : Stage ι J}
    {a : ThinArray.Weight I} {x : FinPlot ι n}
    {α β : ι → ℝ} (L : Space ι ≃L[ℝ] Space ι)

variable {L} {R : Space ι ≃L[ℝ] Space ι} {u : Actor a X Y r} {i : I}
  {g : Point r → Equiv.Perm (Space ι)}

def Frames (u : Actor a X Y r) (i : I) (L R : Space ι ≃L[ℝ] Space ι)
    (g : Point r → Equiv.Perm (Space ι)) :=
  ∀ t z, u.g i t z = R (g t (L.symm z))

lemma Frames.factor (h : Frames u i L R g) (s t : Point r) (y : Equiv.Perm (Space ι)) :
    Slot.push R.symm (u.g i s * y * (u.g i t)⁻¹) =
      g s * Slot.push L.symm y * (g t)⁻¹ := by
  have b (z) : (u.g i t).symm (R z) = L ((g t).symm z) := by
    apply (u.g i t).injective
    rw [Equiv.apply_symm_apply,h,L.symm_apply_apply,Equiv.apply_symm_apply]
  apply Equiv.ext
  intro z
  change R.symm (u.g i s (y ((u.g i t).symm (R z)))) =
    g s (L.symm (y (L ((g t).symm z))))
  rw [b,h,R.symm_apply_apply]

lemma Frames.applied (h : Frames u i L R g) (v : Fin (m+1) → Point r) (y : FinPlot ι m)
    (t : Point m) :
    (linear R.symm (u.applyTo i v y)).val t =
      g (bary v t) * (linear L.symm y).val t * (g (v (Fin.last m)))⁻¹ := by
  change Slot.push R.symm ((u.applyTo i v y).val t) = _
  rw [u.apply_value,h.factor]
  rfl

end HaefligerThurston.Development.Finite
