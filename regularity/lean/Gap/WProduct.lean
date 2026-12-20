import Gap.WProductZero
import Gap.WProductFubini
import Gap.WAct
import Gap.WV
import Gap.WBessel

/-! # Scalar bounds tensorize over all finite coordinate products

The first-coordinate gap produces a finite list of functions on the
remaining coordinates. Bessel bounds their total squared norm without
introducing any dependence on the size of the list. -/

noncomputable section
namespace Gap.W
open MeasureTheory

variable {δ e : ℝ} (S : ScalarData δ e) {n : ℕ}

private lemma trf_sq {f : X n → ℝ} (hf : Continuous f) :
    Integrable (fun x => trf S n f x ^ 2) volume :=
  ((trf_cont S hf).memLp_of_hasCompactSupport (trf_compact S f)).integrable_sq

variable {f : X (n+1) → ℝ}

private lemma rest_sq (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun z : ℝ × X n => rest S f z.1 z.2 ^ 2) (volume.prod volume) :=
  ((rest_cont S hf).memLp_of_hasCompactSupport (rest_compact S hfc)).integrable_sq

private lemma rest_contract (ih : ProductBounds S n) (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    (∫ y, ∫ t, rest S f t y ^ 2) ≤ ∫ x, f x ^ 2 := by
  apply product_rest_le (H := rest S f) (f := f)
    (hf.memLp_of_hasCompactSupport hfc).integrable_sq (rest_sq S hf hfc)
  intro t
  exact ih.norm _ (f_cont_right hf t) (f_compact_right hfc t)

private lemma full_contract (hb : ScalarBounds S) (ih : ProductBounds S n)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∫ x, trf S (n+1) f x ^ 2) ≤ ∫ x, f x ^ 2 := by
  have hi := trf_sq S hf
  rw [integral_cons _ hi]
  apply le_trans _ (rest_contract S ih hf hfc)
  apply integral_mono (integrable_cons hi).integral_prod_right
    (rest_sq S hf hfc).integral_prod_right
  intro y
  simp only [trf_cons]
  exact hb.norm _ (rest_cont_left S hf y) (rest_compact_left S hfc y)

private lemma first_gap (hb : ScalarBounds S) (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    (∫ x, trf S (n+1) f x ^ 2) ≤ e^2 * (∫ y, ∫ t, rest S f t y ^ 2) +
      ∑ j, ∫ y, trf S n (part S j f) y ^ 2 := by
  apply product_line_le (f := trf S (n+1) f) (H := rest S f)
    e (fun j => trf S n (part S j f)) (trf_sq S hf) (rest_sq S hf hfc)
    (fun j => trf_sq S (part_cont S j hf hfc))
  intro y
  simp only [trf_cons]
  have h := hb.gap _ (rest_cont_left S hf y) (rest_compact_left S hfc y)
  simpa only [part_rest S _ hf hfc y] using h

private lemma remaining_gap (hb : ScalarBounds S) (ih : ProductBounds S n)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∑ j, ∫ y, trf S n (part S j f) y ^ 2) ≤
      ((2:ℝ)^n - 1) * e^2 * (2 * (∫ x, f x ^ 2)) +
        ∑ l : Fin (n+1) → S.J, (∫ x, vv S l x * f x)^2 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun (j : S.J) _ =>
    ih.gap (part S j f) (part_cont S j hf hfc) (part_compact S j hfc)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, vv_part_sum S hf hfc] at hs
  have hc : 0 ≤ ((2:ℝ)^n - 1) * e^2 :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (sq_nonneg _)
  exact hs.trans (add_le_add_left (mul_le_mul_of_nonneg_left (part_bessel S hb hf hfc) hc) _)

private theorem bounds_succ (hb : ScalarBounds S) (ih : ProductBounds S n) :
    ProductBounds S (n+1) := by
  refine ⟨fun _ => full_contract S hb ih, ?_⟩
  intro f hf hfc
  apply (first_gap S hb hf hfc).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (rest_contract S ih hf hfc) (sq_nonneg e))
    (remaining_gap S hb ih hf hfc)).trans_eq
  rw [pow_succ]
  ring

/-- The scalar gap with Bessel constant two costs exactly the geometric sum
in the product estimate, independently of the number of low-frequency tests. -/
theorem product_bounds (hb : ScalarBounds S) (n : ℕ) (hn : 0 < n) :
    ProductBounds S n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero => exact bounds_succ S hb (product_bounds_zero S)
  | succ m ih => exact bounds_succ S hb ih

end Gap.W
