import ThinGLClear

/-!
# A uniform generating expression for a proper family of positive linear maps

All columns but the last can be normalized by shears. The last
diagonal entry equals the original positive determinant. No pivot
choice affects the finite number of steps or the chosen row indices.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Rows
open Rapid Set

variable {I J : Type} [Fintype J] [DecidableEq J] {a : Weight I}
  {f : I → Operator J} {s : Finset J} {j : J}

lemma determinant_last (k : Fixed {j} f) (i : I) :
    LinearMap.det (f i) = f i (unit j) j := by
  have e : f i = LinearMap.transvection (coord j).toLinearMap (f i (unit j) - unit j) := by
    apply ext_column
    intro l
    rw [LinearMap.transvection.apply]
    change f i (unit l) = unit l + unit l j • _
    by_cases h : l = j
    · rw [h,same,one_smul,add_sub_cancel]
    rw [k i l (Finset.notMem_singleton.mpr h),other (Ne.symm h),zero_smul,add_zero]
  calc
    _ = LinearMap.det (LinearMap.transvection (coord j).toLinearMap (f i (unit j) - unit j)) :=
      congrArg LinearMap.det e
    _ = _ := by
      rw [LinearMap.transvection.det]
      change 1 + (f i (unit j) j - unit j j) = _
      rw [same,add_sub_cancel]

lemma last (h : Controlled a f) (k : Fixed {j} f) : Generated a f := by
  let d := fun i => f i (unit j) j
  have hd (i : I) : 0 < d i := (h.orientation _).trans_eq (determinant_last k i)
  have hp : Pivot a d := by
    apply pivot_bound h k (Finset.mem_singleton_self j)
    intro i l hl
    rw [Finset.mem_singleton.mp hl]
  have hg : Positive a d := by
    refine ⟨hd,?_,?_⟩
    · have he : (fun i => |f i (unit j) j|) = d :=
        funext fun i => abs_of_pos (hd i)
      exact he ▸ h.entry j j
    have he : (fun i => |(d i)⁻¹|) = d⁻¹ :=
      funext fun i => abs_of_pos (inv_pos.mpr (hd i))
    exact he ▸ hp.inverse
  obtain ⟨g,_,kg,hg',eg⟩ := clear_column h k (Finset.mem_singleton_self j) hp (fun _ => rfl)
  have e : g = fun i => rankOne j (coord j) (d i) := by
    funext i
    apply ext_column
    intro l
    rw [rankOne_apply]
    change g i (unit l) = unit l + ((d i-1)*unit l j) • unit j
    by_cases hl : l = j
    · rw [hl,same,mul_one,eg,sub_smul,one_smul,add_sub_cancel]
    rw [kg i l (Finset.notMem_singleton.mpr hl),other (Ne.symm hl),mul_zero,zero_smul,add_zero]
  apply hg'
  rw [e]
  exact Generated.step j _ _ (Moderate.const _ (norm_nonneg _)) (fun _ => same _) hg

theorem reduce (h : Controlled a f) (k : Fixed s f) : Generated a f := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have e : f = fun _ => LinearMap.id := by
      funext i
      exact ext_column (fun j => k i j (by simp))
    rw [e]
    exact .refl
  | @insert j s hj ih =>
    rcases s.eq_empty_or_nonempty with hs|⟨q,hq⟩
    · subst s
      exact last h k
    have hne : q ≠ j := fun he => hj (he ▸ hq)
    obtain ⟨g,hg,kg,h₀⟩ := shorten h k (Finset.mem_insert_self j s)
      (Finset.mem_insert_of_mem hq) hne
    rw [Finset.erase_insert hj] at kg
    exact h₀ (ih hg kg)

theorem generate (h : Controlled a f) : Generated a f :=
  reduce h (s:=Finset.univ) (by simp [Fixed])

end HaefligerThurston.ThinArray.Internal.Rows
