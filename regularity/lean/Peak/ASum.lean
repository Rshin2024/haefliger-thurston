import Peak.ACupAlg

/-! The ordered cup sum on the orbit and its values on bar relations. -/
noncomputable section
namespace Peak.A
open scoped Classical

variable {d : Shape} {F : Fin d.p → El d} {H : Finset (El d)}

def cup (O : Orbit F H) (b : Fin d.p → El d) : ℝ :=
  ∑' x, cupTerm O b x

theorem cup_zero (O : Orbit F H) (b : Fin d.p → El d)
    (h : ∃ i, flat (forms (b i).val)) : cup O b = 0 := by
  obtain ⟨i,hi⟩ := h
  have hz (x : O.Q) : cupTerm O b x = 0 := by
    unfold cupTerm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (O.zero _ hi _ _)
  simp only [cup,hz,tsum_zero]

private theorem norm_prod_le (u : Fin d.p → ℝ) :
    ‖∏ i, u i‖ ≤ ∑ i, |u i| ^ d.p := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|)
    Finset.univ_nonempty
  rw [Real.norm_eq_abs,Finset.abs_prod]
  calc
    _ ≤ ∏ _i : Fin d.p, |u j| := Finset.prod_le_prod (fun _ _ => abs_nonneg _) hm
    _ = |u j| ^ d.p := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ ≤ _ := Finset.single_le_sum (f := fun i => |u i| ^ d.p)
      (fun _ _ => pow_nonneg (abs_nonneg _) _) hj

/-- Control is needed just for the letters of the given bar simplex. -/
theorem cupTerm_summable (O : Orbit F H) (b : Fin d.p → El d) (hb : ∀ i, b i ∈ H) :
    Summable (cupTerm O b) := by
  have hs (i : Fin d.p) :
      Summable (fun x => |O.W (b i) (tailAct O b i x) i| ^ d.p) :=
    (tailAct O b i).summable_iff.mpr (O.sum _ (hb i) i)
  refine Summable.of_norm_bounded
    (summable_sum fun i (_ : i ∈ Finset.univ) => hs i) fun x => ?_
  exact norm_prod_le (d := d) fun i => O.W (b i) (tailAct O b i x) i

/-- Comparing the increment in a different coordinate forces each witness
to fix the distinguished point. -/
theorem witness_fix (O : Orbit F H) (h : ∀ i j, F i * F j = F j * F i)
    (j : Fin d.p) : O.act (F j) O.point = O.point := by
  obtain ⟨i,hij⟩ : ∃ i : Fin d.p, i ≠ j := by
    by_cases hj : j = 0
    · subst j
      have hp := d.hp
      exact ⟨⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this⟩
    exact ⟨0,Ne.symm hj⟩
  have hw := O.rule (F i) (F j) O.point i
  rw [h i j,O.rule] at hw
  by_contra hn
  simp [O.hit,hij,hn] at hw

theorem cup_perm (O : Orbit F H) (h : ∀ i j, F i * F j = F j * F i)
    (σ : Equiv.Perm (Fin d.p)) : cup O (F ∘ σ) = if σ = 1 then 1 else 0 := by
  have hf := tailAct_fix O (F ∘ σ) O.point (fun i => witness_fix O h (σ i))
  rw [cup,tsum_eq_single O.point]
  · by_cases he : σ = 1
    · rw [ite_eq_left he,cupTerm]
      apply Finset.prod_eq_one
      intro i _
      rw [hf,Function.comp_apply,O.hit]
      exact ite_eq_left ⟨by rw [he]; rfl,rfl⟩
    rw [ite_eq_right he,cupTerm]
    obtain ⟨i,hi⟩ : ∃ i, i ≠ σ i := by
      by_contra! hg
      exact he (Equiv.ext fun i => (hg i).symm)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Function.comp_apply,O.hit]
    exact ite_eq_right fun hg => hi hg.1
  · intro x hx
    unfold cupTerm
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin d.p)) ?_
    rw [Function.comp_apply,O.hit]
    exact ite_eq_right fun hg => hx ((tailAct O (F ∘ σ) 0).injective (hg.2.trans (hf 0).symm))

private theorem sum_reindexed {X ι : Type} [Fintype ι]
    (c : ι → ℝ) (f : ι → X → ℝ) (e : ι → Equiv.Perm X)
    (hs : ∀ j, Summable (f j))
    (hz : ∀ x, ∑ j, c j * f j (e j x) = 0) :
    (∑ j, c j * ∑' x, f j x) = 0 := by
  have h (j : ι) : HasSum (fun x => c j * f j (e j x)) (c j * ∑' x, f j x) := by
    have he := (e j).hasSum_iff.mpr (hs j).hasSum
    exact he.mul_left (c j)
  have hg := hasSum_sum (s := Finset.univ) (f := fun j x => c j * f j (e j x))
    (a := fun j => c j * ∑' x, f j x) (fun j _ => h j)
  simpa only [hz,tsum_zero] using hg.tsum_eq.symm

/-- Sum the pointwise telescoping formula after pulling back the last face
by the action of the last letter. -/
theorem cup_face (O : Orbit F H) (b : Fin (d.p+1) → El d)
    (hb : ∀ j : Fin (d.p+2), ∀ i, M.face j b i ∈ H) :
    (∑ j : Fin (d.p+2), (-1 : ℝ) ^ j.val * cup O (M.face j b)) = 0 := by
  let e (j : Fin (d.p+2)) : Equiv.Perm O.Q :=
    if j = Fin.last (d.p+1) then O.act (b (Fin.last d.p)) else 1
  refine sum_reindexed (fun j : Fin (d.p+2) => (-1 : ℝ) ^ j.val)
    (fun j => cupTerm O (M.face j b)) e (fun j => cupTerm_summable O _ (hb j)) ?_
  intro x
  have he (j : Fin (d.p+2)) :
      e j x = if j = Fin.last (d.p+1) then O.act (b (Fin.last d.p)) x else x := by
    unfold e
    split <;> rfl
  simp only [he]
  exact cupTerm_face O b x

end Peak.A
