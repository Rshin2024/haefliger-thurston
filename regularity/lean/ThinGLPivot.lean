import ThinGLBound

/-!
# A signed pivot and normalization by a pair of shears

When a second row is available, take a largest remaining component,
adding or subtracting it into that row if necessary. Its inverse is
controlled. One further shear makes the desired component exactly one.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Rows
open Rapid Set

variable {I J : Type} [Fintype J] [DecidableEq J] {a : Weight I}
  {f : I → Operator J} {s : Finset J} {j q : J}

lemma sign_choice (x y : ℝ) : |y| ≤ |x+y| ∨ |y| ≤ |x-y| := by
  have h := abs_sub (x+y) (x-y)
  rw [show x+y-(x-y)=2*y by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  by_cases he : |y| ≤ |x+y|
  · exact Or.inl he
  exact Or.inr (by linarith)

lemma choice (hq : q ∈ s) (x : Vec J) :
    ∃ L : Form J, ‖L‖ ≤ 1 ∧ L (unit q) = 0 ∧
      (∀ k ∉ s, L (unit k) = 0) ∧ ∀ k ∈ s, |x k| ≤ |addRow q L x q| := by
  obtain ⟨r,hr,hm⟩ := Finset.exists_max_image s (fun i => |x i|) ⟨q,hq⟩
  by_cases e : r = q
  · subst r
    refine ⟨0,by simp,by simp,fun _ _ => rfl,?_⟩
    intro i hi
    simpa [addRow_hit] using hm i hi
  have h₀ : coord r (unit q) = 0 := other e
  have h₁ (k) (hk : k ∉ s) : coord r (unit k) = 0 := other (fun z => hk (z ▸ hr))
  rcases sign_choice (x q) (x r) with hp|hp
  · exact ⟨coord r,coord_norm _,h₀,h₁,fun k hk => by
      rw [addRow_hit];exact (hm k hk).trans hp⟩
  refine ⟨-coord r,by rw [norm_neg];exact coord_norm _,by rw [neg_apply,h₀,neg_zero],
    fun k hk => by rw [neg_apply,h₁ k hk,neg_zero],?_⟩
  intro k hk
  rw [addRow_hit,neg_apply,← sub_eq_add_neg]
  exact (hm k hk).trans hp

lemma pivot (h : Controlled a f) (k : Fixed s f) (hj : j ∈ s) (hq : q ∈ s) :
    ∃ g : I → Operator J, Controlled a g ∧ Fixed s g ∧ ReducedTo a f g ∧
      Pivot a (fun i => g i (unit j) q) := by
  choose L hl he hs hm using fun i => choice hq (f i (unit j))
  have hc : Moderate a.val (fun i => ‖L i‖) :=
    moderate_smaller (Moderate.one _) (fun _ => norm_nonneg _) hl
  exact ⟨_,h.shear q hc he,k.shear q L hs,shear_reduce q hc he,pivot_bound h k hj hm⟩

lemma set_one (h : Controlled a f) (k : Fixed s f) (hq : q ∈ s) (hne : q ≠ j)
    (hp : Pivot a (fun i => f i (unit j) q)) :
    ∃ g : I → Operator J, Controlled a g ∧ Fixed s g ∧ ReducedTo a f g ∧
      ∀ i, g i (unit j) j = 1 := by
  let t := fun i => (1 - f i (unit j) j) / f i (unit j) q
  have ht : Moderate a.val (fun i => |t i|) := by
    have hx := moderate_add (Moderate.one a.val) (h.entry j j) (fun i => (a.positive i).le)
    apply moderate_smaller (hx.mul hp.inverse) (fun _ => abs_nonneg _)
    intro i
    change |(1 - f i (unit j) j) / f i (unit j) q| ≤ (1 + |f i (unit j) j|) * |(f i (unit j) q)⁻¹|
    rw [div_eq_mul_inv,abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [abs_one] using abs_sub 1 (f i (unit j) j))
      (abs_nonneg _)
  let L := fun i => t i • coord q
  have hl := scalar_cost ht q
  have h₀ (i) : L i (unit j) = 0 := by
    change t i * unit j q = 0
    rw [other hne,mul_zero]
  have hs (i) (l : J) (hl : l ∉ s) : L i (unit l) = 0 := by
    change t i * unit l q = 0
    rw [other (show q ≠ l from fun e => hl (e ▸ hq)),mul_zero]
  refine ⟨_,h.shear j hl h₀,k.shear j L hs,shear_reduce j hl h₀,?_⟩
  intro i
  rw [LinearMap.comp_apply,addRow_hit]
  change f i (unit j) j + ((1 - f i (unit j) j) / f i (unit j) q) * f i (unit j) q = 1
  rw [div_mul_cancel₀ _ (hp.nonzero i),add_sub_cancel]

lemma normalize (h : Controlled a f) (k : Fixed s f) (hj : j ∈ s) (hq : q ∈ s) (hne : q ≠ j) :
    ∃ g : I → Operator J, Controlled a g ∧ Fixed s g ∧ ReducedTo a f g ∧
      ∀ i, g i (unit j) j = 1 := by
  obtain ⟨g,hg,kg,r,hp⟩ := pivot h k hj hq
  obtain ⟨u,hu,ku,t,he⟩ := set_one hg kg hq hne hp
  exact ⟨u,hu,ku,r.trans t,he⟩

end HaefligerThurston.ThinArray.Internal.Rows
