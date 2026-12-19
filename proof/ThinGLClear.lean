import ThinGLPivot

/-!
# Clearing all other entries of a column with a controlled pivot
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Rows
open Rapid Set

variable {I J : Type} [Fintype J] [DecidableEq J] {a : Weight I}
  {f : I → Operator J} {s : Finset J} {j : J} {d : I → ℝ}

lemma clear_list (h : Controlled a f) (k : Fixed s f) (hj : j ∈ s) (hp : Pivot a d)
    (he : ∀ i, f i (unit j) j = d i) (t : Finset J) (ht : j ∉ t) :
    ∃ g : I → Operator J, Controlled a g ∧ Fixed s g ∧ ReducedTo a f g ∧
      (∀ i, g i (unit j) j = d i) ∧ ∀ i, ∀ l ∈ t, g i (unit j) l = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨f,h,k,id,he,by simp⟩
  | @insert r t hr ih =>
    have hne : j ≠ r := fun e => ht (e.symm ▸ Finset.mem_insert_self r t)
    obtain ⟨g,hg,kg,h₀,eg,fg⟩ := ih (fun e => ht (Finset.mem_insert_of_mem e))
    let c := fun i => -g i (unit j) r / d i
    have hc : Moderate a.val (fun i => |c i|) := by
      have e : (fun i => |c i|) =
          (fun i => |g i (unit j) r|) * (fun i => |(d i)⁻¹|) := by
        funext i
        simp only [c,div_eq_mul_inv,abs_mul,abs_neg,Pi.mul_apply]
      rw [e]
      exact (hg.entry j r).mul hp.inverse
    let L := fun i => c i • coord j
    have hl := scalar_cost hc j
    have hn (i) : L i (unit r) = 0 := by
      change c i * unit r j = 0
      rw [other hne,mul_zero]
    have hs (i) (l : J) (hl : l ∉ s) : L i (unit l) = 0 := by
      change c i * unit l j = 0
      rw [other (show j ≠ l from fun e => hl (e ▸ hj)),mul_zero]
    refine ⟨_,hg.shear r hl hn,kg.shear r L hs,h₀.trans (shear_reduce r hl hn),?_,?_⟩
    · intro i
      rw [LinearMap.comp_apply,addRow_miss hne,eg]
    intro i l hl'
    rw [LinearMap.comp_apply]
    rcases Finset.mem_insert.mp hl' with rfl|hl'
    · rw [addRow_hit]
      change g i (unit j) _ + c i * g i (unit j) j = 0
      rw [eg]
      unfold c
      rw [div_mul_cancel₀ _ (hp.nonzero i),add_neg_cancel]
    · exact (addRow_miss (show l ≠ r from fun e => hr (e ▸ hl')) _ _).trans (fg i l hl')

lemma clear_column (h : Controlled a f) (k : Fixed s f) (hj : j ∈ s) (hp : Pivot a d)
    (he : ∀ i, f i (unit j) j = d i) :
    ∃ g : I → Operator J, Controlled a g ∧ Fixed s g ∧ ReducedTo a f g ∧
      ∀ i, g i (unit j) = d i • unit j := by
  obtain ⟨g,hg,kg,h₀,eg,fg⟩ := clear_list h k hj hp he
    (Finset.univ.erase j) (Finset.notMem_erase _ _)
  refine ⟨g,hg,kg,h₀,?_⟩
  intro i
  funext l
  by_cases hl : l = j
  · rw [hl,eg,Pi.smul_apply,same,smul_eq_mul,mul_one]
  rw [fg i l (Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩),Pi.smul_apply,other hl,smul_zero]

lemma shorten (h : Controlled a f) (k : Fixed s f) (hj : j ∈ s) {q : J}
    (hq : q ∈ s) (hne : q ≠ j) :
    ∃ g : I → Operator J, Controlled a g ∧ Fixed (s.erase j) g ∧ ReducedTo a f g := by
  obtain ⟨g,hg,kg,h₀,eg⟩ := normalize h k hj hq hne
  have hp : Pivot a (fun _ => 1) :=
    ⟨fun _ => one_ne_zero,by simpa only [inv_one,abs_one] using Moderate.const a.val zero_le_one⟩
  obtain ⟨u,hu,ku,h₁,eu⟩ := clear_column hg kg hj hp eg
  refine ⟨u,hu,?_,h₀.trans h₁⟩
  intro i l hl
  by_cases he : l = j
  · rw [he,eu,one_smul]
  exact ku i l (fun e => hl (Finset.mem_erase.mpr ⟨he,e⟩))

end HaefligerThurston.ThinArray.Internal.Rows
