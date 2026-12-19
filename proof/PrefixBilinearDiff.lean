import PrefixBilinear
/-!
# The derivative of the finite pairing

Differentiation in each unit direction is (up to a scalar of size O(T))
a difference of two pairings of the original shape, with normalized factors.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase.Blend
open MeasureTheory Smooth Evaluation
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {f : Space ι → ℂ} {s t : Finset (ι → ℤ)} {a b : (ι → ℤ) → ℂ} {M R : ℝ}

omit [DecidableEq ι] in
lemma matrix_smooth (s t : Finset (ι → ℤ)) (f : Space ι → ℂ) (a b : (ι → ℤ) → ℂ) :
    ContDiff ℝ ∞ (matrix s t f a b) :=
  ContDiff.sum fun _ _ => ContDiff.sum fun _ _ => contDiff_const.mul (char_smooth _)

omit [DecidableEq ι] in
lemma diff_sub (k j : ι → ℤ) (v : Space ι) :
    differential (freq (k-j)) v = differential (freq k) v - differential (freq j) v := by
  change Complex.I * (↑(2*Real.pi*⟪freq (k-j),v⟫):ℂ) =
    Complex.I * (↑(2*Real.pi*⟪freq k,v⟫):ℂ) - Complex.I * (↑(2*Real.pi*⟪freq j,v⟫):ℂ)
  rw [freq_sub,inner_sub_left,mul_sub,Complex.ofReal_sub,mul_sub]

def shift (R : ℝ) (v : Space ι) (a : (ι → ℤ) → ℂ) (k : ι → ℤ) :=
  (a k * differential (freq k) v) / (R:ℂ)

omit [DecidableEq ι] in
lemma shift_bound (hR : 0 < R) (v : Space ι) (hv : ‖v‖ = 1)
    (ha : ∀ k ∈ s, ‖a k‖ ≤ 1) (hs : ∀ k ∈ s, ‖differential (freq k)‖ ≤ R) :
    ∀ k ∈ s, ‖shift R v a k‖ ≤ 1 := by
  intro k hk
  rw [shift,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
    div_le_iff₀ hR,one_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (ha k hk)).trans
  apply ((differential (freq k)).le_opNorm v).trans
  rw [hv,mul_one]
  exact hs k hk

omit [DecidableEq ι] in
lemma matrix_diff (s t : Finset (ι → ℤ)) (f : Space ι → ℂ) (a b : (ι → ℤ) → ℂ)
    (hR : 0 < R) (v : Space ι) :
    ⇑((ContinuousLinearMap.apply ℝ ℂ) v) ∘ fderiv ℝ (matrix s t f a b) =
      (R:ℂ) • (matrix s t f (shift R v a) b - matrix s t f a (shift R v b)) := by
  have hn : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  let F := fun k j x => (a k * b j * coeff f (k-j)) * char (freq (k-j)) x
  have hs (k j) : ContDiff ℝ ∞ (F k j) := contDiff_const.mul (char_smooth _)
  have ht (k) : ContDiff ℝ ∞ (fun x => ∑ j ∈ t, F k j x) := ContDiff.sum fun j _ => hs k j
  funext x
  change fderiv ℝ (fun y => ∑ k ∈ s, ∑ j ∈ t, F k j y) x v =
    (R:ℂ) * (matrix s t f (shift R v a) b x - matrix s t f a (shift R v b) x)
  rw [fderiv_fun_sum (A:=fun k y => ∑ j ∈ t, F k j y)
    (fun k _ => (ht k).differentiable (by simp) x),sum_apply,
    matrix,matrix,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _
  rw [fderiv_fun_sum (A:=F k) (fun j _ => (hs k j).differentiable (by simp) x),
    sum_apply,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  unfold F
  rw [fderiv_const_mul ((char_smooth _).differentiable (by simp) x),char_deriv]
  change (a k * b j * coeff f (k-j)) *
    (char (freq (k-j)) x * differential (freq (k-j)) v) = _
  rw [diff_sub,shift,shift]
  field_simp

lemma matrix_estimate (hf : Continuous f) (hm : 0 ≤ M) (h : ∀ x, ‖f x‖ ≤ M)
    (ha : ∀ k ∈ s, ‖a k‖ ≤ 1) (hb : ∀ j ∈ t, ‖b j‖ ≤ 1)
    (hR : 0 < R) (hs : ∀ k ∈ s, ‖differential (freq k)‖ ≤ R)
    (ht : ∀ j ∈ t, ‖differential (freq j)‖ ≤ R) (x : Space ι) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (matrix s t f a b) x‖ ≤
      (2*R)^r * (M * (s.card+t.card:ℝ) * volume.real (cell ι)) := by
  have hV : 0 ≤ volume.real (cell ι) := measureReal_nonneg
  induction r generalizing a b with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact matrix_bound hf hm h ha hb x
  | succ r ih =>
    rw [←norm_iteratedFDeriv_fderiv]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro u
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have e := ((ContinuousLinearMap.apply ℝ ℂ) v).iteratedFDeriv_comp_left
      (((matrix_smooth s t f a b).fderiv_right (m:=∞) (by simp)).contDiffAt)
      (show (r:WithTop ℕ∞) ≤ ∞ by simp) (x:=x)
    let P := matrix s t f (shift R v a) b
    let Q := matrix s t f a (shift R v b)
    rw [matrix_diff s t f a b hR] at e
    have hp : ContDiffAt ℝ r P x := ((matrix_smooth ..).of_le (by simp)).contDiffAt
    have hq : ContDiffAt ℝ r Q x := ((matrix_smooth ..).of_le (by simp)).contDiffAt
    have hh := (iteratedFDeriv ℝ r ((R:ℂ) • (P-Q)) x).le_opNorm u
    change iteratedFDeriv ℝ r ((R:ℂ) • (P-Q)) x = _ at e
    rw [e] at hh
    apply hh.trans
    rw [←e,iteratedFDeriv_const_smul_apply (f:=P-Q) (hp.sub hq),norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,iteratedFDeriv_sub_apply hp hq]
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ ∏ i, ‖u i‖ from Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hR.le).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add (ih (shift_bound hR v hv ha hs) hb)
      (ih ha (shift_bound hR v hv hb ht))) hR.le).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

end HaefligerThurston.Prefix.Phase.Blend
