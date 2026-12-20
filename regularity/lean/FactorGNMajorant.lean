import FactorGNJets

/-!
# Turning the interpolation bound into a pointwise majorant

The nonnegative auxiliary function is continuous with compact support.
Its integral is controlled by the squared upper derivative norm, and it
can therefore be used directly in the many-factor Hölder estimate.
-/

noncomputable section
namespace HaefligerThurston.Factor.GN
open Real MeasureTheory Set

def loss (m j : ℕ) := (2*(m:ℝ)) ^ ((j:ℝ)*((m:ℝ)-j))

lemma level_square {m j : ℕ} {A H : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H) :
    (level m A H j)^2 = (loss m j)^2 * (A^2)^((1:ℝ)-(j:ℝ)/m) * (H^2)^((j:ℝ)/m) := by
  unfold level loss
  rw [mul_pow,mul_pow,← rpow_mul_natCast ha,← rpow_natCast_mul ha,
    ← rpow_mul_natCast hh,← rpow_natCast_mul hh]
  rw [mul_comm (1-(j:ℝ)/m),mul_comm ((j:ℝ)/m)]

lemma exponent_cancel {m j : ℕ} (hm : 0 < m) (hj : 0 < j) :
    power m j * ((j:ℝ)/m) = 2 := by
  unfold power
  rw [max_eq_left hj]
  field_simp

variable {X : Type*}

def massFn (m j : ℕ) (A H : ℝ) (f : X → ℝ) (x : X) :=
  H^2 * |normalized (level m A H j) f x| ^ power m j

lemma scalar_identity {m j : ℕ} {A H : ℝ} (hm : 0 < m) (hj : 0 < j)
    (ha : 0 < A) (hh : 0 < H) (f : X → ℝ) (x : X) :
    |f x|^2 = (loss m j)^2 * (A^2)^((1:ℝ)-(j:ℝ)/m) * (massFn m j A H f x)^((j:ℝ)/m) := by
  have hl := level_pos hm ha hh j
  rw [massFn,mul_rpow (sq_nonneg _) (rpow_nonneg (abs_nonneg _) _),
    ← rpow_mul (abs_nonneg _), exponent_cancel hm hj, rpow_two,
    ← mul_assoc,← level_square ha.le hh.le,← mul_pow]
  change |f x|^2 = (level m A H j * |(level m A H j)⁻¹ * f x|)^2
  rw [abs_mul,abs_of_pos (inv_pos.mpr hl),mul_inv_cancel_left₀ hl.ne']

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
  {m j : ℕ} {A H : ℝ} {f : X → ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
lemma mass_cont (hm : 0 < m) (hc : Continuous f) :
    Continuous (massFn m j A H f) :=
  continuous_const.mul ((continuous_const.mul hc).abs.rpow_const
    fun _ => Or.inr (power_pos hm j).le)

omit [MeasurableSpace X] [BorelSpace X] in
lemma mass_support (hm : 0 < m) (hk : HasCompactSupport f) :
    HasCompactSupport (massFn m j A H f) := by
  apply hk.comp_left (g := fun y => H^2 * |(level m A H j)⁻¹*y| ^ power m j)
  simp [zero_rpow (power_pos hm j).ne']

omit [TopologicalSpace X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
lemma mass_integral (hm : 0 < m) (ha : 0 < A) (hh : 0 < H)
    (h : (moment μ (power m j) f) ^ (power m j)⁻¹ ≤ level m A H j) :
    (∫ x, massFn m j A H f x ∂μ) ≤ H^2 := by
  have hl := level_pos hm ha hh j
  have hp := power_pos hm j
  have h1 := (rpow_inv_le_iff_of_pos (moment_nn ..) hl.le hp).mp h
  rw [normalized_moment μ hl] at h1
  have he : moment μ (power m j) (normalized (level m A H j) f) ≤ 1 :=
    le_of_mul_le_mul_left (by simpa using h1) (show 0 < level m A H j ^ power m j by positivity)
  unfold massFn
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (sq_nonneg _) he

/-- A convenient form for the later change of variables and Hölder steps. -/
def Majorizes (μ : Measure X) (A H θ C : ℝ) (u : X → ℝ) : Prop :=
  ∃ G : X → ℝ, Continuous G ∧ HasCompactSupport G ∧ (∀ x, 0 ≤ G x) ∧
    (∫ x, G x ∂μ) ≤ H^2 ∧ ∀ x, u x ^ 2 ≤ C * (A^2)^(1-θ) * G x ^ θ

/-- A finite sum of squared components uses one common majorant.
The dimension cost is explicit and independent of the field. -/
theorem sum_majorizes [T2Space X] {I : Type*} [Fintype I] (hm : 0 < m) (hj : 0 < j) (hj' : j ≤ m)
    (ha : 0 < A) (hh : 0 < H) (F : I → X → ℝ) (u : X → ℝ)
    (hc : ∀ i, Continuous (F i)) (hk : ∀ i, HasCompactSupport (F i))
    (h : ∀ i, (moment μ (power m j) (F i)) ^ (power m j)⁻¹ ≤ level m A H j)
    (hs : ∀ x, u x ^ 2 ≤ ∑ i, |F i x| ^ 2) :
    Majorizes μ A H ((j:ℝ)/m) (((Fintype.card I : ℝ)+1)^2 * (loss m j)^2) u := by
  let d := (Fintype.card I : ℝ) + 1
  let T := fun i => massFn m j A H (F i)
  let G := fun x => (∑ i, T i x) / d
  have hd : 1 ≤ d := by unfold d; simp
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hT : ∀ i x, 0 ≤ T i x := fun _ _ => mul_nonneg (sq_nonneg _) (rpow_nonneg (abs_nonneg _) _)
  have hG : ∀ x, 0 ≤ G x := fun x =>
    div_nonneg (Finset.sum_nonneg fun i _ => hT i x) hd'.le
  have htc (i : I) : Continuous (T i) := mass_cont hm (hc i)
  have htk (i : I) : HasCompactSupport (T i) := mass_support hm (hk i)
  have hti (i : I) : Integrable (T i) μ := (htc i).integrable_of_hasCompactSupport (htk i)
  refine ⟨G, (continuous_finsetSum _ (fun i _ => htc i)).div_const _,?_,hG,?_,?_⟩
  · apply HasCompactSupport.intro (isCompact_iUnion fun i => (htk i).isCompact)
    intro x hx
    have he (i : I) : T i x = 0 := by
      by_contra hn
      exact hx (mem_iUnion.mpr ⟨i,subset_tsupport (T i) hn⟩)
    simp [G,he]
  · unfold G
    rw [integral_div,integral_finsetSum _ (fun i _ => hti i),div_le_iff₀ hd']
    apply (Finset.sum_le_sum (fun i _ => mass_integral μ hm ha hh (h i))).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm (H^2)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
  · intro x
    have ht : (j:ℝ)/m ≤ 1 := (div_le_one (by positivity : 0 < (m:ℝ))).mpr
      (by exact_mod_cast hj')
    have hpow : d ^ ((j:ℝ)/m) ≤ d :=
      (rpow_le_rpow_of_exponent_le hd ht).trans_eq (rpow_one _)
    let L := (loss m j)^2 * (A^2)^(1-(j:ℝ)/m)
    have hL : 0 ≤ L := by unfold L; positivity
    have hy (i : I) : |F i x|^2 ≤ L * (d * G x ^ ((j:ℝ)/m)) := by
      have htx : T i x ≤ d*G x := by
        unfold G
        rw [mul_div_cancel₀ _ hd'.ne']
        exact Finset.single_le_sum (f := fun i => T i x) (fun _ _ => hT _ x) (Finset.mem_univ _)
      rw [scalar_identity hm hj ha hh]
      apply mul_le_mul_of_nonneg_left _ hL
      apply (rpow_le_rpow (hT i x) htx (by positivity : 0 ≤ (j:ℝ)/m)).trans
      rw [mul_rpow hd'.le (hG _)]
      exact mul_le_mul_of_nonneg_right hpow (rpow_nonneg (hG _) _)
    apply (hs x).trans
    apply (Finset.sum_le_sum (fun i _ => hy i)).trans
    rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (Fintype.card I : ℝ) ≤ d from le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hL (mul_nonneg hd'.le (rpow_nonneg (hG _) _))))
    unfold d L
    exact le_of_eq (by ring)

end HaefligerThurston.Factor.GN
