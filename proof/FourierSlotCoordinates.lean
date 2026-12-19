import FourierSlotSeams
/-!
# Physical chart for the reserved coordinates with unit half-period
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open Graph Graph.Color
variable {N : ℕ} {M : Localize.Markers ι N} {R : Set ι} {a : ι→ℝ} {z : Space ι}

namespace Boxes

variable {i : ι} {c : Code M R}
open ThinArray.Slit

open ThinArray.Internal.Comparison (Trivial)

abbrev Free (R : Set ι) := {i // i∉R} → ℝ
abbrev Room (R : Set ι) := ThinArray.Sheet.E (Free R) R Trivial

def split (R : Set ι) : Space ι ≃L[ℝ] Room R :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun z := (fun i => z i.val,fun i => 2*z i.val,0)
    invFun x := WithLp.toLp 2 (fun i => if h : i∈R then x.2.1 ⟨i,h⟩/2 else x.1 ⟨i,h⟩)
    left_inv z := by
      ext i
      dsimp only
      split
      · ring
      · rfl
    right_inv x := by
      refine Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))
      · funext i
        simp [i.property]
      · funext i
        simp [i.property];ring
    map_add' z y := by
      refine Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _))
      funext i;dsimp;ring
    map_smul' u z := by
      refine Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _))
      funext i;dsimp;ring }

def offset (a : ι→ℝ) (R : Set ι) : Room R :=
  (0,fun i => -(2*a i.val)-1,0)

def chart (a : ι→ℝ) (R : Set ι) : Space ι ≃ Room R where
  toFun z := split R z + offset a R
  invFun z := (split R).symm (z-offset a R)
  left_inv z := by dsimp only;rw [add_sub_cancel_right,ContinuousLinearEquiv.symm_apply_apply]
  right_inv z := by dsimp only;rw [ContinuousLinearEquiv.apply_symm_apply,sub_add_cancel]

lemma value (a : ι→ℝ) (R : Set ι) (z : Space ι) (i : R) :
    (chart a R z).2.1 i=coord a z i.val := by
  change 2*z i.val+(-(2*a i.val)-1)=_
  unfold coord;ring

lemma fixed (R : Set ι) (z : Space ι) (i : R) :
    (split R z).2.1 i=2*z i.val := rfl

lemma result (a : ι→ℝ) (R : Set ι) (z y : Space ι) :
    chart a R (z+y)=chart a R z+split R y := by
  change split R (z+y)+offset a R=_
  rw [map_add,add_right_comm];rfl

def edge (R : Set ι) (j : R) (r : ℤ) : Space ι :=
  WithLp.toLp 2 (fun i => if i=j.val then (r:ℝ) else 0)

lemma to_deck (R : Set ι) (j : R) (r : ℤ) :
    edge R j r∈Prefix.Phase.Lattice (Prefix.Phase.standard ι) := by
  have h : project (edge R j r)=project (0:Space ι) := by
    funext i
    change circle (if i=j.val then (r:ℝ) else 0)=circle 0
    split
    · exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨r,by simp⟩
    · rfl
  simpa only [sub_zero] using period_fiber h

lemma on_step (R : Set ι) (j : R) (r : ℤ) :
    split R (edge R j r)=ThinArray.Sheet.step (Free R) Trivial j (2*r) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))
  · funext i
    change (if i.val=j.val then (r:ℝ) else 0)=0
    exact ite_eq_right (fun h : i.val=j.val => i.property (h.symm ▸ j.property))
  · funext i
    change 2*(if i.val=j.val then (r:ℝ) else 0)=(Pi.single j (2*(r:ℝ)) : R→ℝ) i
    by_cases h : i=j
    · subst i;simp
    simp [h,show i.val≠j.val from fun e => h (Subtype.ext e)]

end Boxes

end HaefligerThurston.Fourier.Slot
