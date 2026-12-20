import Family.MHalfDefs

/-! The last three faces of one higher simplex compare the two halves to the whole. -/
noncomputable section
namespace HTFamily.M
open FiniteOrderTools FiniteOrderTools.Hur

variable {k : ℕ}

private def middle (s : S (k+2)) : S (k+1) := by
  refine halfSimplex (fun i : Fin k => s.val i.castSucc.castSucc.castSucc)
    (s.val (Fin.last k).castSucc.castSucc + s.val (Fin.last (k+1)).castSucc / 2)
    (s.val (Fin.last (k+1)).castSucc / 2 + s.val (Fin.last (k+2)))
    (fun _ => s.property.1 _)
    (add_nonneg (s.property.1 _) (div_nonneg (s.property.1 _) zero_le_two))
    (add_nonneg (div_nonneg (s.property.1 _) zero_le_two) (s.property.1 _)) ?_
  have h := s.property.2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
  linarith only [h]

private lemma mid_init (s : S (k+2)) (i : Fin k) :
    (middle s).val i.castSucc.castSucc = s.val i.castSucc.castSucc.castSucc := by
  simp [middle, halfSimplex]

private lemma mid_penult (s : S (k+2)) :
    (middle s).val (Fin.last k).castSucc =
      s.val (Fin.last k).castSucc.castSucc + s.val (Fin.last (k+1)).castSucc / 2 := by
  simp [middle, halfSimplex]

private lemma mid_last (s : S (k+2)) :
    (middle s).val (Fin.last (k+1)) =
      s.val (Fin.last (k+1)).castSucc / 2 + s.val (Fin.last (k+2)) := by
  simp [middle, halfSimplex]

private def middleMap (k : ℕ) : C(S (k+2), S (k+1)) := by
  refine ⟨middle, ?_⟩
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  change Continuous (fun s : S (k+2) => (middle s).val i)
  have coord (j : Fin (k+3)) : Continuous (fun s : S (k+2) => s.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  cases i using Fin.lastCases with
  | last =>
    simp_rw [mid_last]
    exact ((coord _).div_const _).add (coord _)
  | cast i =>
    cases i using Fin.lastCases with
    | last =>
      simp_rw [mid_penult]
      exact (coord _).add ((coord _).div_const _)
    | cast i =>
      simp_rw [mid_init]
      exact coord _

private lemma insBefore (i : Fin (k+3)) (s : S (k+1)) (j : Fin (k+2))
    (h : j.castSucc < i) : (Hur.insert i s).val j.castSucc = s.val j := by
  have e := insert_other i s j
  rwa [Fin.succAbove_of_castSucc_lt _ _ h] at e

private lemma insAfter (i : Fin (k+3)) (s : S (k+1)) (j : Fin (k+2))
    (h : i ≤ j.castSucc) : (Hur.insert i s).val j.succ = s.val j := by
  have e := insert_other i s j
  rwa [Fin.succAbove_of_le_castSucc _ _ h] at e

private lemma midFirst (s : S (k+1)) :
    middle (Hur.insert (Fin.last k).castSucc.castSucc s) = upper k s := by
  let p := (Fin.last k).castSucc.castSucc
  have e : (Hur.insert p s).val (Fin.last (k+1)).castSucc = s.val (Fin.last k).castSucc :=
    insAfter p s (Fin.last k).castSucc le_rfl
  have d : (Hur.insert p s).val (Fin.last (k+2)) = s.val (Fin.last (k+1)) :=
    insAfter p s (Fin.last (k+1)) (Fin.castSucc_le_castSucc_iff.mpr (Fin.castSucc_lt_last _).le)
  change middle (Hur.insert p s) = _
  apply Subtype.ext
  funext i
  cases i using Fin.lastCases with
  | last => rw [mid_last, upper_last, e, d]
  | cast i =>
    cases i using Fin.lastCases with
    | last => rw [mid_penult, upper_penult, e, insert_zero, zero_add]
    | cast i =>
      rw [mid_init, upper_init]
      exact insBefore p s _ (by simp [p])

private lemma midSecond (s : S (k+1)) :
    middle (Hur.insert (Fin.last (k+1)).castSucc s) = s := by
  let p := (Fin.last (k+1)).castSucc
  have e : (Hur.insert p s).val (Fin.last k).castSucc.castSucc =
      s.val (Fin.last k).castSucc := insBefore p s _ (by simp [p])
  have d : (Hur.insert p s).val (Fin.last (k+2)) = s.val (Fin.last (k+1)) :=
    insAfter p s (Fin.last (k+1)) le_rfl
  change middle (Hur.insert p s) = _
  apply Subtype.ext
  funext i
  cases i using Fin.lastCases with
  | last => rw [mid_last, d, insert_zero, zero_div, zero_add]
  | cast i =>
    cases i using Fin.lastCases with
    | last => rw [mid_penult, e, insert_zero, zero_div, add_zero]
    | cast i =>
      rw [mid_init]
      exact insBefore p s _ (by simp [p])

private lemma midThird (s : S (k+1)) :
    middle (Hur.insert (Fin.last (k+2)) s) = lower k s := by
  have e (i : Fin (k+2)) : (Hur.insert (Fin.last (k+2)) s).val i.castSucc = s.val i :=
    insBefore _ s i i.castSucc_lt_last
  apply Subtype.ext
  funext i
  cases i using Fin.lastCases with
  | last => rw [mid_last, lower_last, e, insert_zero, add_zero]
  | cast i =>
    cases i using Fin.lastCases with
    | last => rw [mid_penult, lower_penult, e, e]
    | cast i => rw [mid_init, lower_init, e]

private lemma signs {A : Type} [AddCommGroup A] (k : ℕ) (x a b : A)
    (h : (-1:ℤ)^k • b + (-1:ℤ)^(k+1) • x + (-1:ℤ)^(k+2) • a = 0) :
    x = a + b := by
  have e : (-1:ℤ)^k • (b + -x + a) = 0 := by
    simpa only [smul_add, smul_neg, pow_succ, mul_neg_one, neg_smul, neg_neg] using h
  have z : b + -x + a = 0 := by
    rcases neg_one_pow_eq_or ℤ k with h|h <;>
      simpa only [h, one_smul, neg_smul, neg_eq_zero] using e
  exact (sub_eq_zero.mp ((show a+b-x = b + -x + a by abel).trans z)).symm

theorem bisect {k : ℕ} {Y A : Type} [TopologicalSpace Y] [AddCommGroup A] {y : Y}
    (w : C(S (k+1),Y) → A)
    (hw : ∀ g : C(S (k+2),Y), ∑ i : Fin (k+3), (-1:ℤ)^i.val • w (face i g) = 0)
    (f a b : C(S (k+1),Y)) (hf : Based y f)
    (ha : ∀ x, f (lower k x) = a x) (hb : ∀ x, f (upper k x) = b x) :
    w f - w (ContinuousMap.const _ y) =
      (w a - w (ContinuousMap.const _ y)) + (w b - w (ContinuousMap.const _ y)) := by
  let c : C(S (k+1),Y) := ContinuousMap.const _ y
  let g := f.comp (middleMap k)
  have old (i : Fin k) : face i.castSucc.castSucc.castSucc g = c := by
    apply ContinuousMap.ext
    intro s
    change f (middle (Hur.insert i.castSucc.castSucc.castSucc s)) = y
    apply hf
    exact ⟨i.castSucc.castSucc, (mid_init _ i).trans (insert_zero _ _)⟩
  have hb' : face (Fin.last k).castSucc.castSucc g = b := by
    apply ContinuousMap.ext
    intro s
    exact (congrArg f (midFirst s)).trans (hb s)
  have hf' : face (Fin.last (k+1)).castSucc g = f :=
    ContinuousMap.ext (fun s => congrArg f (midSecond s))
  have ha' : face (Fin.last (k+2)) g = a := by
    apply ContinuousMap.ext
    intro s
    exact (congrArg f (midThird s)).trans (ha s)
  have hc : ∀ i : Fin (k+3), face i (ContinuousMap.const (S (k+2)) y) = c :=
    fun _ => rfl
  have h : (∑ i : Fin (k+3), (-1:ℤ)^i.val • (w (face i g) - w c)) = 0 := by
    have h0 := hw (ContinuousMap.const _ y)
    simp only [hc] at h0
    simp only [smul_sub, Finset.sum_sub_distrib, hw, h0, sub_self]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
  simp only [old, hb', hf', ha', sub_self, smul_zero, Finset.sum_const_zero, zero_add,
    Fin.val_castSucc, Fin.val_last] at h
  exact signs k (w f - w c) (w a - w c) (w b - w c) h

end HTFamily.M
