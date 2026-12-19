import FourierSlotReserve
/-!
# Rank-one compression along any unit vector of the permitted subspace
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

open ThinArray ThinArray.Slit
variable {I : Type} {a : Weight I} {W : Witness a} {s : I→ℝ}
   {N j : ℕ} {σ : Localize.Label ι N}


structure Axis (ι : Type) [Fintype ι] where
  vector : Space ι
  unit : ‖vector‖=1

namespace Axis

theorem choose (σ : Localize.Label ι N) (e : σ.budget m) (h : m<Fintype.card ι) :
    ∃ u : Axis ι, u.vector ∈ σ.directions := by
  obtain ⟨x,hx,y⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (σ.nonzero e h)
  exact ⟨⟨_,norm_smul_inv_norm y⟩,σ.directions.smul_mem _ hx⟩

variable (u : Axis ι)

def modify (t : ℝ) : Space ι →L[ℝ] Space ι :=
  ContinuousLinearMap.id ℝ (Space ι) + (exp t-1) • ((innerSL ℝ u.vector).smulRight u.vector)

lemma change_value (t : ℝ) (x : Space ι) :
    u.modify t x=x+((exp t-1)*⟪u.vector,x⟫) • u.vector := by
  change x+(exp t-1) • (⟪u.vector,x⟫ • u.vector)=_
  rw [smul_smul]

lemma proj (t : ℝ) (x : Space ι) :
    ⟪u.vector,u.modify t x⟫=exp t*⟪u.vector,x⟫ := by
  rw [change_value,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,u.unit]
  ring

lemma composition (s t : ℝ) (x : Space ι) :
    u.modify s (u.modify t x)=u.modify (s+t) x := by
  rw [change_value,u.proj,change_value,change_value,add_assoc,←add_smul,exp_add]
  congr 2
  ring

lemma unit_apply (x : Space ι) : u.modify 0 x=x := by
  rw [change_value,exp_zero,sub_self,zero_mul,zero_smul,add_zero]

def change (t : ℝ) : Space ι ≃L[ℝ] Space ι :=
  { (u.modify t).toLinearMap with
    invFun := u.modify (-t)
    left_inv := fun x => (u.composition (-t) t x).trans (by rw [neg_add_cancel,unit_apply])
    right_inv := fun x => (u.composition t (-t) x).trans (by rw [add_neg_cancel,unit_apply])
    continuous_toFun := (u.modify t).continuous
    continuous_invFun := (u.modify (-t)).continuous }

lemma change_apply (t : ℝ) (x : Space ι) : u.change t x=u.modify t x := rfl
lemma inverse_apply (t : ℝ) (x : Space ι) : (u.change t).symm x=u.modify (-t) x := rfl

lemma transverse (t : ℝ) {x : Space ι} (h : ⟪u.vector,x⟫=0) : u.modify t x=x := by
  rw [change_value,h,mul_zero,zero_smul,add_zero]

lemma protects (a : u.vector∈σ.directions) (t : ℝ) :
    Preserves (u.change t) (σ.reserved:Set ι) where
  coord i hi x := by
    rw [inverse_apply,change_value,PiLp.add_apply,PiLp.smul_apply,σ.coordinate a i hi,
      smul_zero,add_zero]
  along v hv := by
    apply u.transverse
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : i∈σ.reserved
    · rw [σ.coordinate a i h,inner_zero_left]
    rw [hv _ h,inner_zero_right]

lemma size (t : ℝ) (x : Space ι) :
    ‖u.modify t x‖ ≤ (2+exp t)*‖x‖ := by
  rw [change_value]
  apply (norm_add_le ..).trans
  rw [norm_smul,u.unit,mul_one,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  have e := abs_real_inner_le_norm u.vector x
  rw [u.unit,one_mul] at e
  have a : |exp t-1|≤exp t+1 := by rw [abs_le];constructor <;> linarith [exp_pos t]
  nlinarith [mul_le_mul a e (abs_nonneg _) (by positivity)]

lemma compress (t : ℝ) (x : Space ι) (h : 0≤t) : ‖u.change (-t) x‖ ≤ 3*‖x‖ :=
  (u.size (-t) x).trans (mul_le_mul_of_nonneg_right
    (by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr h)]) (norm_nonneg _))

end Axis

end HaefligerThurston.Fourier.Slot
