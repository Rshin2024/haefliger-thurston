import Orbit.VHilbert

/-! # A rectangular operator supported on finitely many permutation graphs -/
noncomputable section
namespace HTOrbit.V
open scoped Classical

variable {ι J G : Type}

/-- A bounded weighted permutation placed in one row block. -/
private theorem blockShift (e : Equiv.Perm ι) (j : J) (w : ι → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hw : ∀ a, |w a| ≤ b) :
    ∃ U : H ι →L[ℝ] H (J × ι),
      (∀ (x : H ι) k a, U x (k,a) = if k = j then w a * x (e a) else 0) ∧ ‖U‖ ≤ b := by
  let f (x : H ι) (p : J × ι) := if p.1 = j then w p.2 * x (e p.2) else 0
  have hs (x : H ι) (S : Finset (J × ι)) :
      ∑ p ∈ S, (f x p)^2 ≤ (b * ‖x‖)^2 := by
    let D := S.filter fun p => p.1 = j
    let t : J × ι → ι := fun p => e p.2
    have hi : Set.InjOn t (D : Set (J × ι)) := by
      intro p hp q hq h
      exact Prod.ext (((Finset.mem_filter.mp hp).2).trans (Finset.mem_filter.mp hq).2.symm)
        (e.injective h)
    calc
      _ = ∑ p ∈ D, (f x p)^2 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p hS hn
        have hn' : p.1 ≠ j := fun he => hn (Finset.mem_filter.mpr ⟨hS, he⟩)
        simp [f, hn']
      _ ≤ ∑ p ∈ D, (b * x (t p))^2 := by
        apply Finset.sum_le_sum
        intro p h
        have hj := (Finset.mem_filter.mp h).2
        simp only [f, hj, ite_true, t, mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw p.2) 2
      _ = ∑ a ∈ D.image t, (b * x a)^2 := by rw [Finset.sum_image hi]
      _ ≤ (b * ‖x‖)^2 := by
        simp only [mul_pow, ← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [← sq_tsum]
        exact (sq_summable x).sum_le_tsum _ fun _ _ => sq_nonneg _
  let T : H ι →ₗ[ℝ] H (J × ι) :=
    { toFun := fun x => ofSq (f x) (hs x)
      map_add' := by
        intro x y
        apply lp.ext
        funext p
        change f (x + y) p = f x p + f y p
        by_cases h : p.1 = j <;> simp [f, h, mul_add]
      map_smul' := by
        intro r x
        apply lp.ext
        funext p
        change f (r • x) p = r * f x p
        by_cases h : p.1 = j <;> simp [f, h, mul_left_comm] }
  have hT (x : H ι) : ‖T x‖ ≤ b * ‖x‖ := by
    exact (norm_ofSq_le (f x) (hs x)).trans_eq (Real.sqrt_sq (mul_nonneg hb (norm_nonneg _)))
  exact ⟨T.mkContinuous b hT, fun _ _ _ => rfl, T.mkContinuous_norm_le hb hT⟩

/-- Resolve coincident permutation images once at each entry, then sum the weighted shifts. -/
theorem sparse_op (ρ : G → Equiv.Perm ι) (F : Finset G) (D : Finset J)
    (B : J × ι → ι → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hB : ∀ j a c, |B (j,a) c| ≤ b)
    (hoff : ∀ j a c, B (j,a) c ≠ 0 → j ∈ D ∧ ∃ g ∈ F, ρ g a = c) :
    ∃ U : H ι →L[ℝ] H (J × ι),
      (∀ j a c, entry U (j,a) c = B (j,a) c) ∧ ‖U‖ ≤ D.card * (F.card : ℝ) * b := by
  let sel (j : J) (a c : ι) (g : G) : Prop :=
    ∃ h : B (j,a) c ≠ 0, g = (hoff j a c h).2.choose
  let w (j : J) (g : G) (a : ι) :=
    if sel j a (ρ g a) g then B (j,a) (ρ g a) else 0
  have hw (j : J) (g : G) (a : ι) : |w j g a| ≤ b := by
    unfold w
    split
    · exact hB _ _ _
    · simpa using hb
  choose U hU hnorm using fun (j : J) (g : G) => blockShift (ρ g) j (w j g) b hb (hw j g)
  have happ (j k : J) (a c : ι) (g : G) :
      U j g (δ c) (k,a) = if k = j ∧ sel k a c g then B (k,a) c else 0 := by
    rw [hU, δ_apply]
    by_cases hk : k = j
    · subst k
      by_cases hc : ρ g a = c
      · simp [w, hc]
      · have hn : ¬ sel j a c g := by
          rintro ⟨h, hg⟩
          apply hc
          rw [hg]
          exact (hoff j a c h).2.choose_spec.2
        simp [hc, hn]
    · simp [hk]
  refine ⟨∑ j ∈ D, ∑ g ∈ F, U j g, ?_, ?_⟩
  · intro j a c
    simp only [entry, sum_apply, lp.coeFn_sum, Finset.sum_apply, happ]
    by_cases h : B (j,a) c = 0
    · simp [h]
    let g := (hoff j a c h).2.choose
    have hg : g ∈ F := (hoff j a c h).2.choose_spec.1
    rw [Finset.sum_eq_single_of_mem j (hoff j a c h).1]
    · rw [Finset.sum_eq_single_of_mem g hg]
      · exact ite_eq_left ⟨rfl, h, rfl⟩
      · intro k _ hk
        exact ite_eq_right fun he => hk he.2.choose_spec
    · intro k _ hk
      exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun he => hk he.1.symm
  · calc
      _ ≤ ∑ j ∈ D, ‖∑ g ∈ F, U j g‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ D, ∑ _g ∈ F, b := by
        apply Finset.sum_le_sum
        intro j _
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => hnorm j g)
      _ = _ := by simp [mul_assoc]

end HTOrbit.V
