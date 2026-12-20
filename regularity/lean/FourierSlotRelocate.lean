import FourierSlotLayers
/-!
# Affine transport of the actual readings into the rectangular slit model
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
variable [DecidableEq ι] {I : Type} {u : Direction I R} {β : ThinArray.Weight I}
   {W : ThinArray.Witness β}


def act (a : ι→ℝ) (R : Set ι) (f : Equiv.Perm (Space ι)) : Equiv.Perm (Room R) :=
  (chart a R).symm.trans (f.trans (chart a R))

omit [DecidableEq ι] in
lemma act_apply (a : ι→ℝ) (R : Set ι) (f : Equiv.Perm (Space ι)) (z : Room R) :
    act a R f z=chart a R (f ((chart a R).symm z)) := rfl

omit [DecidableEq ι] in
lemma act_inv (a : ι→ℝ) (R : Set ι) (f : Equiv.Perm (Space ι)) :
    act a R f⁻¹=(act a R f)⁻¹ := rfl

omit [DecidableEq ι] in
lemma act_mul (a : ι→ℝ) (R : Set ι) (f g : Equiv.Perm (Space ι)) :
    act a R (f*g)=act a R f*act a R g := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply,act_apply,act_apply,act_apply,Equiv.Perm.mul_apply,
    Equiv.symm_apply_apply]

omit [DecidableEq ι] in
lemma drift (a : ι→ℝ) (R : Set ι) (f : Equiv.Perm (Space ι)) (z : Room R) :
    act a R f z-z=split R (f ((chart a R).symm z)-(chart a R).symm z) := by
  rw [act_apply,map_sub]
  change split R _+offset a R-z= _-split R ((split R).symm (z-offset a R))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  abel

omit [DecidableEq ι] in
lemma step_input (a : ι→ℝ) (R : Set ι) (z : Room R) (v : Space ι) :
    (chart a R).symm (z+split R v)=(chart a R).symm z+v := by
  apply (chart a R).injective
  rw [Equiv.apply_symm_apply,result,Equiv.apply_symm_apply]

omit [DecidableEq ι] in
lemma step_fit (a : ι→ℝ) (R : Set ι) (z : Room R) (v : Space ι)
    {f : Equiv.Perm (Space ι)}
    (h : f ((chart a R).symm z+v)=f ((chart a R).symm z)+v) :
    act a R f (z+split R v)=act a R f z+split R v := by
  rw [act_apply,act_apply,step_input,h,result]

omit [DecidableEq ι] in
lemma distance (a : ι→ℝ) (R : Set ι) (x y : Room R) :
    dist ((chart a R).symm x) ((chart a R).symm y) ≤
      ‖(split R).symm.toContinuousLinearMap‖ * dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  change ‖(split R).symm (x-offset a R) - (split R).symm (y-offset a R)‖ ≤ _
  rw [←map_sub,sub_sub_sub_cancel_right]
  exact (split R).symm.toContinuousLinearMap.le_opNorm _

variable {F : I→Point n→Equiv.Perm (Space ι)}

omit [DecidableEq ι] in
lemma joint (a : ι→ℝ) (R : Set ι)
    (h : ThinArray.Extension W (fun i t z => F i t z-z)) :
    ThinArray.Extension W (fun i t z => act a R (F i t) z-z) := by
  obtain ⟨u,b,e⟩ := h
  let L := (ContinuousLinearMap.id ℝ (Param n)).prodMap (split R).symm.toContinuousLinearMap
  have g := ((b.pre L).translate (fun _ => ((0:Param n),-offset a R))).post
    (split R).toContinuousLinearMap
  refine ⟨_,g,?_⟩
  filter_upwards [e] with i hi
  intro t z
  change split R (u i (0+t.val,(split R).symm (-offset a R+z)))=_
  rw [zero_add,neg_add_eq_sub,hi,drift];rfl

end Boxes

end HaefligerThurston.Fourier.Slot
