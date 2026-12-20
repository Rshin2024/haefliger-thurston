import CollarL2Scale

/-!
# A fixed outer chart composed with a small variable displacement

The outer chart is first normalized by a scalar. Its derivative costs
can therefore be taken outside the Sobolev composition estimate. The
common support ball has radius four throughout.
-/

noncomputable section
namespace HaefligerThurston.Collar.Sobolev
open MeasureTheory Metric Set Rapid
open HaefligerThurston.Factor.Coordinates HaefligerThurston.Factor.Geometry
open HaefligerThurston.Factor.Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {n m : ℕ} {f : Space I → Space I} {g h : Diff (Space I)} {M : ℝ}

open HaefligerThurston.Factor.Partitions

def epsilon (I : Type) [Fintype I] :=
  ((2:ℝ) + Real.sqrt (Fintype.card (Fin 2 → I)))⁻¹

lemma epsilon_pos (I : Type) [Fintype I] : 0 < epsilon I := by unfold epsilon; positivity

lemma epsilon_half (I : Type) [Fintype I] : epsilon I ≤ 1/2 := by
  rw [epsilon,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_right (Real.sqrt_nonneg _))

lemma epsilon_one (I : Type) [Fintype I] : epsilon I ≤ 1 :=
  (epsilon_half _).trans (by norm_num)

lemma second_jet (hf : ContDiff ℝ ∞ f) (h : Size f (max n 3) (epsilon I)) (x : Space I) :
    ‖components I f 2 x‖ ≤ 1 := by
  apply (op_to_array hf 2 x).trans
  apply (mul_le_mul_of_nonneg_left (h x 2 (by omega)) (Real.sqrt_nonneg _)).trans
  rw [epsilon,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

omit [DecidableEq I] in
lemma small_map (hh : gauge h 3 ≤ epsilon I) : SmallMap (homeo h) (move h) where
  value x := by change act h x = x + (act h x - x); abel
  smooth := smooth_move h
  inverse := smooth h⁻¹
  half x := by
    rw [← norm_iteratedFDeriv_one]
    exact (gauge_size h 3 x 1 (by decide)).trans (hh.trans (epsilon_half I))

omit [DecidableEq I] in
lemma affine (h : Diff (Space I)) (d : ℕ) (hd : 2 ≤ d) (x : Space I) :
    iteratedFDeriv ℝ d (homeo h) x = iteratedFDeriv ℝ d (move h) x := by
  change iteratedFDeriv ℝ d (act h) x = _
  rw [move_plus,iteratedFDeriv_add ((smooth_move h).of_le (by simp)) contDiff_id,Pi.add_apply]
  have e : iteratedFDeriv ℝ d (id : Space I → Space I) x = 0 := by
    apply ContinuousMultilinearMap.ext; intro v
    exact id_zero hd x v
  rw [e,add_zero]

abbrev pool (I : Type) [Fintype I] := closedBall (0:Space I) 4

omit [DecidableEq I] in
lemma fixed_outside (hh : Inside h.val 3) (x : Space I) (hx : x ∉ pool I) : act h x = x := by
  rw [pool,mem_closedBall_zero_iff] at hx
  exact hh x (by linarith)

omit [DecidableEq I] in
lemma outside (hh : Inside h.val 3) (x : Space I) (hx : x ∉ pool I) : homeo h x ∉ pool I :=
  (show homeo h x = x from fixed_outside hh _ hx).symm ▸ hx

lemma controlled (hf : ContDiff ℝ ∞ f) (hF : ∀ x ∉ pool I, f x = 0)
    (f₀ : Size f (max n 3) (epsilon I)) (hh : Inside h.val 3) (h₀ : gauge h 3 ≤ epsilon I) :
    Controls μ (pool I) (pool I) n 2 (2 ^ Module.finrank ℝ (Space I)) 1
      (1 + supTotal μ 4 n + H μ n h) f (move h) (homeo h) := by
  have e := small_map h₀
  have hn := H_nn μ n h
  have hs := supTotal_nn μ 4 n
  have b := (sup_total μ 4 hf hF (f₀.mono (le_max_left n 3) (epsilon_one I))).trans_eq
    (mul_one _)
  refine ⟨zero_lt_one,le_rfl,by linarith,hf,smooth_move h,smooth h,smooth h⁻¹,hF,
    fun x hx => sub_eq_zero.mpr (fixed_outside hh x hx),outside hh,second_jet hf f₀,
    second_jet (n:=3) (smooth_move h) ((gauge_size h 3).mono le_rfl h₀),?_,?_,
    fun x => (e.speeds x).1,fun x => det_bound μ _ (e.speeds x).2,affine h⟩
  · exact ((order_le_total μ (Nat.sub_le _ _) _).trans b).trans (by linarith)
  · exact (order_le_total μ (Nat.sub_le _ _) _).trans (le_add_of_nonneg_left (by linarith))

theorem normalized_order (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : Space I → Space I} {h : Diff (Space I)},
      ContDiff ℝ ∞ f → (∀ x ∉ pool I, f x = 0) → Size f (max n 3) (epsilon I) →
      Inside h.val 3 → gauge h 3 ≤ epsilon I →
      orderNorm μ n (f ∘ act h) ≤ K * (1 + H μ n h) := by
  by_cases hn : 3 < n
  · let J := (2:ℝ) ^ Module.finrank ℝ (Space I)
    obtain ⟨C,hC,q⟩ := composition_order μ (isCompact_closedBall (0:Space I) 4)
      (isCompact_closedBall (0:Space I) 4) hn (by norm_num : 1 ≤ (2:ℝ))
      (show 1 ≤ J from one_le_pow₀ (by norm_num))
    let S := supTotal μ 4 n
    have hs : 0 ≤ S := supTotal_nn ..
    refine ⟨1 + 2^n * Real.sqrt J * S + C*(1+S),by positivity,?_⟩
    intro f h hf hF f₀ hh h₀
    have hc := controlled μ hf hF f₀ hh h₀
    have hL (x) : ‖fderiv ℝ f x‖ ≤ 1 := by
      rw [← norm_iteratedFDeriv_one]
      exact (f₀ x 1 (by omega)).trans (epsilon_one I)
    apply (q hc hL).trans
    have h1 : orderNorm μ n f ≤ S := by
      apply (order_le_total μ le_rfl f).trans
      exact (sup_total μ 4 hf hF (f₀.mono (le_max_left n 3) (epsilon_one I))).trans_eq (mul_one _)
    have h2 : orderNorm μ n (move h) ≤ H μ n h := order_le_total μ le_rfl _
    have h3 := H_nn μ n h
    have h4 : 0 ≤ (2:ℝ)^n * Real.sqrt J := by positivity
    change 1 * orderNorm μ n (move h) +
      (2^n * Real.sqrt J * orderNorm μ n f + C*(1+S+H μ n h)) ≤ _
    linarith only [h2,mul_le_mul_of_nonneg_left h1 h4, mul_nonneg
      (mul_nonneg h4 hs) h3,mul_nonneg (mul_nonneg hC hs) h3]
  · have hs := supPrice_nn μ 4 n
    refine ⟨supPrice μ 4 n * ((n.factorial:ℝ)*1*2^n), by positivity, ?_⟩
    intro f h hf hF f₀ hh h₀
    apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (H_nn μ n h)))
    apply sup_order μ 4 (hf.comp (smooth h)) (fun x hx => hF _ (outside hh _ hx))
    intro x
    apply norm_iteratedFDeriv_comp_le hf (smooth h) (by simp) x
      ((f₀ _).mono (le_max_left _ _) (epsilon_one I))
    intro i hi hir
    have h1 := (gauge_size h 3 x).mono (by omega : n ≤ 3) (h₀.trans (epsilon_one I))
    simpa only [one_add_one_eq_two] using act_bound h1 i hi hir

end HaefligerThurston.Collar.Sobolev
