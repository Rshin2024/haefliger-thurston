import Pair.MxFeaturesDefs
import Mathlib.Data.Fin.Tuple.Basic

/-! # Algebra and separation for bounded Lipschitz functions of finite features -/
noncomputable section
namespace HTPair.Mx

variable {d : Shape} {J K : ℕ}

/-- Selection, including repeated indices, does not increase the product distance. -/
theorem featureSubset_dist_le (j : Fin K → Fin J) (z z' : Features d J) :
    dist (featureSubset j z) (featureSubset j z') ≤ dist z z' := by
  simp only [featureSubset, Prod.dist_eq]
  refine max_le_max le_rfl (max_le_max ?_ (max_le_max ?_ (max_le_max ?_ ?_)))
  · exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist z.2.1 z'.2.1 (j i)
  · exact (dist_pi_le_iff dist_nonneg).mpr fun ij =>
      dist_le_pi_dist z.2.2.1 z'.2.2.1 (j ij.1, j ij.2)
  · exact (dist_pi_le_iff dist_nonneg).mpr fun ij =>
      dist_le_pi_dist z.2.2.2.1 z'.2.2.2.1 (j ij.1, j ij.2)
  · exact (dist_pi_le_iff dist_nonneg).mpr fun ij =>
      dist_le_pi_dist z.2.2.2.2 z'.2.2.2.2 (j ij.1, j ij.2)

private def Controlled (H : Features d J → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ (∀ z, |H z| ≤ C) ∧ ∀ z z', |H z - H z'| ≤ C * dist z z'

private theorem Controlled.select {H : Features d K → ℝ} (h : Controlled H) (j : Fin K → Fin J) :
    Controlled (H ∘ featureSubset j) := by
  obtain ⟨C,hC,hb,hl⟩ := h
  exact ⟨C,hC,fun _ => hb _,fun x y => (hl _ _).trans
    (mul_le_mul_of_nonneg_left (featureSubset_dist_le j x y) (zero_le_one.trans hC))⟩

variable {Y G : Type} [TopologicalSpace Y]
  {features : ∀ J : ℕ, (Fin J → G) → Y → Features d J} {W V : C(Y, ℝ)}

/-- Constants require no orbit labels and ignore the frequency. -/
theorem realizable_const (features : ∀ J : ℕ, (Fin J → G) → Y → Features d J) (c : ℝ) :
    Realizable features (ContinuousMap.const Y c) := by
  refine ⟨0, Fin.elim0, fun _ => c, ⟨max 1 |c|, le_max_left _ _,
    fun _ => le_max_right _ _, ?_⟩, fun _ => rfl⟩
  intro x y
  rw [sub_self,abs_zero]
  exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) dist_nonneg

/-- Append the orbit tuples and keep the same frequency in both projections. -/
private theorem common_tuple (hW : Realizable features W) (hV : Realizable features V)
    (hc : FeatureCompat features) :
    ∃ (N : ℕ) (f : Fin N → G) (H L : Features d N → ℝ),
      Controlled H ∧ Controlled L ∧
      (∀ y, W y = H (features N f y)) ∧ (∀ y, V y = L (features N f y)) := by
  obtain ⟨J,f,H,hH,eH⟩ := hW
  obtain ⟨K,g,L,hL,eL⟩ := hV
  refine ⟨J+K, Fin.append f g, H ∘ featureSubset (Fin.castAdd K),
    L ∘ featureSubset (Fin.natAdd J), Controlled.select hH _,
    Controlled.select hL _, ?_, ?_⟩
  · intro y
    have ef : Fin.append f g ∘ Fin.castAdd K = f := funext (Fin.append_left f g)
    rw [Function.comp_apply, hc, ef, eH]
  · intro y
    have eg : Fin.append f g ∘ Fin.natAdd J = g := funext (Fin.append_right f g)
    rw [Function.comp_apply, hc, eg, eL]

theorem Realizable.add (hW : Realizable features W) (hV : Realizable features V)
    (hc : FeatureCompat features) : Realizable features (W + V) := by
  obtain ⟨N,f,H,L,⟨A,hA,hH,lH⟩,⟨B,hB,hL,lL⟩,eH,eL⟩ := common_tuple hW hV hc
  refine ⟨N,f,fun x => H x + L x,
    ⟨A+B,hA.trans (le_add_of_nonneg_right (zero_le_one.trans hB)),?_,?_⟩,?_⟩
  · intro x
    exact (abs_add_le ..).trans (add_le_add (hH x) (hL x))
  · intro x y
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le ..).trans (add_le_add (lH x y) (lL x y))
  · intro y
    exact congrArg₂ (· + ·) (eH y) (eL y)

theorem Realizable.mul (hW : Realizable features W) (hV : Realizable features V)
    (hc : FeatureCompat features) : Realizable features (W * V) := by
  obtain ⟨N,f,H,L,⟨A,hA,hH,lH⟩,⟨B,hB,hL,lL⟩,eH,eL⟩ := common_tuple hW hV hc
  have hA' := zero_le_one.trans hA
  have hB' := zero_le_one.trans hB
  have hAB : A*B ≤ A*B + A*B := le_add_of_nonneg_right (mul_nonneg hA' hB')
  refine ⟨N,f,fun x => H x * L x,
    ⟨A*B+A*B,(one_le_mul_of_one_le_of_one_le hA hB).trans hAB,?_,?_⟩,?_⟩
  · intro x
    rw [abs_mul]
    exact (mul_le_mul (hH x) (hL x) (abs_nonneg _) hA').trans hAB
  · intro x y
    rw [show H x * L x - H y * L y = (H x - H y) * L x + H y * (L x - L y) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add
      (mul_le_mul (lH x y) (hL x) (abs_nonneg _) (mul_nonneg hA' dist_nonneg))
      (mul_le_mul (hH y) (lL x y) (abs_nonneg _) hA')).trans ?_
    exact le_of_eq (by ring)
  · intro y
    exact congrArg₂ (· * ·) (eH y) (eL y)

/-- A clipped distance to one observed value separates any distinguishable pair. -/
theorem feature_separates (hcont : ∀ J f, Continuous (features J f))
    (hsep : ∀ x y : Y, x ≠ y → ∃ (J : ℕ) (f : Fin J → G), features J f x ≠ features J f y) :
    ∀ x y : Y, x ≠ y → ∃ W : C(Y,ℝ), Realizable features W ∧ W x ≠ W y := by
  intro x y hxy
  obtain ⟨J,f,hd⟩ := hsep x y hxy
  let H (z : Features d J) := min 1 (dist z (features J f x))
  let W : C(Y,ℝ) := ⟨fun t => H (features J f t),
    continuous_const.min ((hcont J f).dist continuous_const)⟩
  refine ⟨W,⟨J,f,H,⟨1,le_rfl,?_,?_⟩,fun _ => rfl⟩,?_⟩
  · intro z
    rw [abs_of_nonneg (show 0 ≤ H z from le_min zero_le_one dist_nonneg)]
    exact min_le_left _ _
  · intro z z'
    rw [one_mul]
    apply (abs_min_sub_min_le_max ..).trans
    exact max_le (by rw [sub_self,abs_zero]; exact dist_nonneg) (abs_dist_sub_le ..)
  · change min 1 (dist (features J f x) (features J f x)) ≠ H (features J f y)
    rw [dist_self, min_eq_right zero_le_one]
    exact (lt_min zero_lt_one (dist_pos.mpr hd.symm)).ne

end HTPair.Mx
