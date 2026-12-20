import CollarOuter

/-! Linear high-order Sobolev bounds for either side of a composition
with a fixed smooth chart. The constants are polynomial in chart jets. -/

noncomputable section
namespace HaefligerThurston.Collar.Sobolev
open MeasureTheory Metric Set Rapid
open HaefligerThurston.Factor.Coordinates HaefligerThurston.Factor.Geometry
open HaefligerThurston.Factor.Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {n m : ℕ} {f : Space I → Space I} {g h : Diff (Space I)} {M : ℝ}


theorem normalized_total (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : Space I → Space I} {h : Diff (Space I)},
      ContDiff ℝ ∞ f → (∀ x ∉ pool I, f x = 0) → Size f (max n 3) (epsilon I) →
      Inside h.val 3 → gauge h 3 ≤ epsilon I →
      total μ n (f ∘ act h) ≤ K * (1 + H μ n h) := by
  choose C hC e using normalized_order μ
  refine ⟨∑ j ∈ Finset.range (n+1), C j, Finset.sum_nonneg (fun _ _ => hC _),?_⟩
  intro f h hf hs hc hh he
  rw [total,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have a := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact (e i hf hs (hc.mono (max_le_max a le_rfl) le_rfl) hh he).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (total_mono μ a _)) (hC _))

theorem outer_total (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {g h : Diff (Space I)} {M : ℝ}, 1 ≤ M →
      Inside g.val 4 → gauge g (max n 3) ≤ M → Inside h.val 3 → gauge h 3 ≤ epsilon I →
      total μ n (move g ∘ act h) ≤ K*M*(1 + H μ n h) := by
  obtain ⟨K,hK,e⟩ := normalized_total μ n
  have hp := epsilon_pos I
  refine ⟨K / epsilon I,by positivity,?_⟩
  intro g h M hM hg hb hh he
  have hm := zero_lt_one.trans_le hM
  let a := epsilon I / M
  have ha : 0 < a := div_pos hp hm
  have hu : Size (a • move g) (max n 3) (epsilon I) := by
    intro x i hi
    rw [iteratedFDeriv_const_smul_apply
      ((smooth_move g).contDiffAt.of_le (by simp)), norm_smul, Real.norm_of_nonneg ha.le]
    apply (mul_le_mul_of_nonneg_left ((gauge_size g _ x i hi).trans hb) ha.le).trans
    exact (div_mul_cancel₀ _ hm.ne').le
  have hs : ∀ x ∉ pool I, (a • move g) x = 0 := by
    intro x hx
    rw [Pi.smul_apply,show move g x = 0 from sub_eq_zero.mpr
      ((Inside.fixes (u:=g) hg) x hx),smul_zero]
  have hcomp := e ((smooth_move g).const_smul a) hs hu hh he
  change total μ n (a • (move g ∘ act h)) ≤ _ at hcomp
  rw [total_scale μ ((smooth_move g).comp (smooth h)) ha.le] at hcomp
  apply le_of_mul_le_mul_left _ ha
  apply hcomp.trans
  exact le_of_eq (by unfold a;field_simp)

theorem left_product (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {g h : Diff (Space I)} {M : ℝ}, 1 ≤ M →
      Inside g.val 4 → gauge g (max n 3) ≤ M → Inside h.val 3 → gauge h 3 ≤ epsilon I →
      H μ n (g*h) ≤ K*M*(1 + H μ n h) := by
  obtain ⟨K,hK,e⟩ := outer_total μ n
  refine ⟨K+1,by positivity,?_⟩
  intro g h M hM hg hb hh he
  rw [H,move_mul]
  have hk : HasCompactSupport (move g ∘ act h) := (move_compact g).comp_homeomorph (homeo h)
  apply (total_add μ ((smooth_move g).comp (smooth h)) (smooth_move h) hk (move_compact h) n).trans
  apply (add_le_add (e hM hg hb hh he) le_rfl).trans
  rw [add_mul K,one_mul,add_mul]
  exact add_le_add le_rfl ((le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (add_nonneg zero_le_one (H_nn μ n h)) hM))

theorem right_product {g h : Diff (Space I)} (hM : 1 ≤ M) (hg : Inside g.val 4)
    (hf : gauge g (max n 3) + 1 ≤ M) (hi : gauge g⁻¹ (max n 3) + 1 ≤ M) :
    H μ n (h*g) ≤ sumCost I n * M^(n+Module.finrank ℝ (Space I)) * H μ n h +
      supTotal μ 4 n * M := by
  have hj (i : ℕ) (e : 1 ≤ i) (k : i ≤ n) (x : Space I) :
      ‖iteratedFDeriv ℝ i (homeo g) x‖ ≤ M^i :=
    (act_bound (gauge_size g (max n 3) x) i e (k.trans (le_max_left _ _))).trans
      (pow_le_pow_left₀ (add_nonneg (gauge_nn ..) zero_le_one) hf _)
  have hd (x : Space I) : ‖fderiv ℝ (homeo g).symm x‖ ≤ M := by
    change ‖fderiv ℝ (act g⁻¹) x‖ ≤ M
    rw [← norm_iteratedFDeriv_one]
    have h' := act_bound (gauge_size g⁻¹ (max n 3) x) 1 le_rfl (by omega)
    rw [pow_one] at h'
    exact h'.trans hi
  rw [H,move_mul]
  have hk : HasCompactSupport (move h ∘ act g) := (move_compact h).comp_homeomorph (homeo g)
  apply (total_add μ ((smooth_move h).comp (smooth g)) (smooth_move g) hk (move_compact g) n).trans
  exact add_le_add (total_pull μ (T:=homeo g) (smooth_move h) (move_compact h)
    (smooth g) (smooth g⁻¹) hM hd hj) ((H_of_gauge μ hg n).trans
      (mul_le_mul_of_nonneg_left ((Rapid.gauge_mono _ (le_max_left _ _)).trans
        ((le_add_of_nonneg_right zero_le_one).trans hf)) (supTotal_nn ..)))

end HaefligerThurston.Collar.Sobolev
