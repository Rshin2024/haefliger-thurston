import PrefixMultiplier
/-!
# Orthogonality and energy of finite characters on the standard tile
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase.Blend
open MeasureTheory Smooth Evaluation
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev cell (ι : Type) [Fintype ι] := tile (standard ι)

omit [DecidableEq ι] in
lemma char_add (k l x : Space ι) :
    char (k+l) x = char k x * char l x := by
  rw [char,char,char,inner_add_left,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

omit [DecidableEq ι] in
lemma char_neg (k x : Space ι) : char (-k) x = conj (char k x) := by
  rw [char,char,←Complex.exp_conj,inner_neg_left,mul_neg,Complex.ofReal_neg,
    map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,mul_neg]

omit [Fintype ι] [DecidableEq ι] in
lemma freq_sub (k l : ι → ℤ) : freq (k-l) = freq k - freq l := by
  ext i; simp [freq]

lemma char_zero {k : ι → ℤ} (hk : k≠0) :
    (∫ x in cell ι, char (freq k) x) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h;exact hk (funext h)
  have h := derivative_zero volume (char_smooth (freq k)) (freq_dual k).per (unit i)
  have e : (fun x => fderiv ℝ (char (freq k)) x (unit i)) =
      fun x => char (freq k) x * differential (freq k) (unit i) := by rw [char_deriv];rfl
  rw [e,integral_mul_const] at h
  apply (mul_eq_zero.mp h).resolve_right
  change Complex.I * (↑(2*Real.pi*⟪freq k,unit i⟫):ℂ) ≠ 0
  rw [real_inner_comm,unit,EuclideanSpace.inner_single_left]
  simp [freq,Real.pi_ne_zero,hi,Complex.I_ne_zero]

lemma orthogonal (k l : ι → ℤ) :
    (∫ x in cell ι, char (freq k) x * conj (char (freq l) x)) =
      if k=l then (volume.real (cell ι):ℂ) else 0 := by
  have h : (fun x => char (freq k) x * conj (char (freq l) x)) = char (freq (k-l)) :=
    funext fun x => by rw [freq_sub,sub_eq_add_neg,char_add,char_neg]
  rw [h]
  by_cases e : k=l
  · subst l
    have eh : char (freq (0:ι → ℤ)) = fun _ => 1 := by
      have en : freq (0:ι → ℤ) = 0 := by ext i;simp [freq]
      funext x; simp [char,en]
    rw [sub_self,eh,setIntegral_const,Complex.real_smul,mul_one,ite_eq_left rfl]
  · rw [ite_eq_right e]
    exact char_zero (sub_ne_zero.mpr e)

def polyChar (s : Finset (ι → ℤ)) (a : (ι → ℤ) → ℂ) (x : Space ι) :=
  ∑ k ∈ s, a k * char (freq k) x

omit [DecidableEq ι] in
lemma poly_cont (s : Finset (ι → ℤ)) (a : (ι → ℤ) → ℂ) :
    Continuous (polyChar s a) := by
  apply continuous_finsetSum;intro i _
  exact continuous_const.mul (char_smooth _).continuous

lemma energy (s : Finset (ι → ℤ)) (a : (ι → ℤ) → ℂ) :
    (∫ x in cell ι, ‖polyChar s a x‖^2) =
      (∑ k ∈ s, ‖a k‖^2) * volume.real (cell ι) := by
  let F := fun (k l : ι → ℤ) (x : Space ι) =>
    a k * conj (a l) * (char (freq k) x * conj (char (freq l) x))
  have hc (k l) : Continuous (F k l) := continuous_const.mul
    ((char_smooth _).continuous.mul (char_smooth _).continuous.star)
  have he (k : ι → ℤ) : Continuous (fun x => ∑ l ∈ s, F k l x) :=
    continuous_finsetSum _ fun l _ => hc k l
  have heq : (fun x => (↑(‖polyChar s a x‖^2):ℂ)) = fun x => ∑ k ∈ s, ∑ l ∈ s, F k l x := by
    funext x
    rw [Complex.sq_norm,←Complex.mul_conj,polyChar,map_sum,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [map_mul];unfold F;ring
  apply Complex.ofReal_injective
  have eq : (↑(∫ x in cell ι, ‖polyChar s a x‖^2):ℂ) =
      ∫ x in cell ι, (↑(‖polyChar s a x‖^2):ℂ) :=
    (integral_ofReal (𝕜:=ℂ) (μ:=volume.restrict (cell ι)) (f:=fun x => ‖polyChar s a x‖^2)).symm
  rw [eq,heq,integral_finsetSum (μ:=volume.restrict (cell ι)) (f:=fun k x => ∑ l ∈ s, F k l x) s (fun k _ => on_tile (ι:=ι) (f:=fun x => ∑ l ∈ s, F k l x) volume (standard ι) (he k)),
    Complex.ofReal_mul,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro k hk
  rw [integral_finsetSum (μ:=volume.restrict (cell ι)) (f:=F k) s (fun l _ => on_tile (ι:=ι) (f:=F k l) volume (standard ι) (hc k l)),Finset.sum_eq_single_of_mem k hk]
  · unfold F
    rw [integral_const_mul,orthogonal,ite_eq_left rfl,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  · intro l _ hl
    unfold F
    rw [integral_const_mul,orthogonal,ite_eq_right (Ne.symm hl),mul_zero]

lemma energy_bound (s : Finset (ι → ℤ)) (a : (ι → ℤ) → ℂ)
    (ha : ∀ k ∈ s, ‖a k‖ ≤ 1) :
    (∫ x in cell ι, ‖polyChar s a x‖^2) ≤ s.card * volume.real (cell ι) := by
  rw [energy]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  exact (Finset.sum_le_card_nsmul s _ 1 (fun i hi =>
    pow_le_one₀ (norm_nonneg _) (ha i hi))).trans_eq (by simp)

end HaefligerThurston.Prefix.Phase.Blend
