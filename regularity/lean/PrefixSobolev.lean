import PrefixFourierDir
/-!
# Fourier decay and the ordinary Sobolev tail

The norm integrates the squared Fréchet operator norms over the unit
tile and sums the derivative orders. This definition suffices in every
finite dimension. All constants are independent of the input.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Smooth Evaluation Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {T M : ℝ} {d s r : ℕ} {f : Space ι → ℂ}

def squareAt (r : ℕ) (F : Space ι → Y) :=
  ∫ x in Blend.cell ι, ‖iteratedFDeriv ℝ r F x‖^2

def Hnorm (d : ℕ) (F : Space ι → Y) :=
  Real.sqrt (∑ r ∈ Finset.range (d+1), squareAt r F)

omit [DecidableEq ι] in
lemma Hnorm_nn (d : ℕ) (F : Space ι → Y) : 0 ≤ Hnorm d F := Real.sqrt_nonneg _

omit [DecidableEq ι] in
lemma squareAt_nn (r : ℕ) (F : Space ι → Y) : 0 ≤ squareAt r F :=
  integral_nonneg fun _ => sq_nonneg _

omit [DecidableEq ι] in
lemma squareAt_le (h : r ≤ d) (F : Space ι → Y) :
    Real.sqrt (squareAt r F) ≤ Hnorm d F :=
  Real.sqrt_le_sqrt (Finset.single_le_sum (fun k _ => squareAt_nn k F)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))

omit [DecidableEq ι] in
lemma squareAt_mono {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Space ι → Y} {G : Space ι → Z} (hg : ContDiff ℝ ∞ G)
    (h : ∀ x, ‖iteratedFDeriv ℝ r F x‖ ≤ ‖iteratedFDeriv ℝ s G x‖) :
    squareAt r F ≤ squareAt s G :=
  integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Blend.integrable ((hg.continuous_iteratedFDeriv (by simp)).norm.pow 2))
    (Filter.Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (h x) 2)

lemma integral_le_square (hf : Continuous f) :
    (∫ x in Blend.cell ι, ‖f x‖) ≤ Real.sqrt (squareAt 0 f) := by
  let v := ∫ x in Blend.cell ι, ‖f x‖
  have a : Integrable (fun x => 2*v*‖f x‖) (volume.restrict (Blend.cell ι)) :=
    Blend.integrable (continuous_const.mul hf.norm)
  have b : Integrable (fun x => ‖f x‖^2) (volume.restrict (Blend.cell ι)) :=
    Blend.integrable (hf.norm.pow 2)
  have c : Integrable (fun _ => v^2) (volume.restrict (Blend.cell ι)) :=
    Blend.integrable continuous_const
  have e (x) : 2*v*‖f x‖ ≤ ‖f x‖^2 + v^2 := by nlinarith [sq_nonneg (v-‖f x‖)]
  have h := integral_mono a (b.add c) e
  change (∫ x in Blend.cell ι, 2*v*‖f x‖) ≤ ∫ x in Blend.cell ι, ‖f x‖^2+v^2 at h
  rw [integral_const_mul,integral_add b c,setIntegral_const,Blend.volume_one,one_smul] at h
  change 2*v*v ≤ _ at h
  apply Real.le_sqrt_of_sq_le
  simp only [squareAt,norm_iteratedFDeriv_zero]
  change v^2 ≤ _
  linarith

lemma coeff_zero_bound (hf : Continuous f) (m : ι → ℤ) :
    ‖coeff f m‖ ≤ Real.sqrt (squareAt 0 f) := by
  apply le_trans _ (integral_le_square hf)
  exact norm_integral_le_of_norm_le (Blend.integrable hf.norm)
    (Filter.Eventually.of_forall fun x => by
      change ‖char _ x * f x‖ ≤ _
      rw [norm_mul,char_norm,one_mul])

omit [DecidableEq ι] in
lemma diff_unit {k : Space ι} (hk : 0 < ‖k‖) :
    ‖differential k (‖k‖⁻¹ • k)‖ = |2*Real.pi*‖k‖| := by
  change ‖Complex.I * (↑(2*Real.pi*⟪k,‖k‖⁻¹ • k⟫):ℂ)‖ = _
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  have e : ‖k‖⁻¹ * ‖k‖^2 = ‖k‖ := by field_simp
  rw [e]

lemma coeff_decay (hf : ContDiff ℝ ∞ f) (hp : Periodic (standard ι) f) (d : ℕ)
    (m : ι → ℤ) (hm : 0 < ‖freq m‖) :
    |2*Real.pi*‖freq m‖|^d * ‖coeff f m‖ ≤ Real.sqrt (squareAt d f) := by
  induction d generalizing f with
  | zero => rw [pow_zero,one_mul];exact coeff_zero_bound hf.continuous m
  | succ d ih =>
    let v := ‖freq m‖⁻¹ • freq m
    have hv : ‖v‖ = 1 := by
      rw [show v = _ from (rfl : v = ‖freq m‖⁻¹ • freq m),norm_smul,norm_inv,
        Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hm.ne']
    have e := ih (dirC_smooth hf v) (hp.dir hf v)
    rw [coeff_dir hf hp,norm_mul,show ‖differential (freq m) v‖ = _ from diff_unit hm] at e
    rw [pow_succ,mul_assoc]
    exact e.trans (Real.sqrt_le_sqrt (squareAt_mono hf (fun x => dirC_norm hf hv x d)))

lemma ordinary_tail (P : Cutoff ι T) (hf : ContDiff ℝ ∞ f) (hp : Periodic (standard ι) f)
    (ht : 1 ≤ T) (hd : s+Fintype.card ι < d) (x : Space ι) (hr : r ≤ s) :
    ‖iteratedFDeriv ℝ r (f-P.truncate f) x‖ ≤
      Hnorm d f * (2 * 6^Fintype.card ι * T⁻¹^(d-s-Fintype.card ι)) :=
  P.estimate hf.continuous hp ht hd (Hnorm_nn d f)
    (fun m hm => (coeff_decay hf hp d m ((zero_lt_one.trans_le ht).trans hm)).trans
      (squareAt_le le_rfl f)) x r hr

end HaefligerThurston.Prefix.Phase
