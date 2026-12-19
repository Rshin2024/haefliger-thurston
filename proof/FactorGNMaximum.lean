import FactorGNScale

/-!
# Gagliardo–Nirenberg interpolation by a finite maximum principle

No estimate at an intermediate order is given. The finite family
condition says that each such derivative has a predecessor in some
direction and a successor obtained by differentiating in that same
direction. The family of all ordered partials has this property.
-/

noncomputable section
namespace HaefligerThurston.Factor.GN
open Real MeasureTheory
open scoped ContDiff

structure Family (X J : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (m : ℕ) where
  ord : J → ℕ
  f : J → X → ℝ
  le : ∀ i, ord i ≤ m
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  compact : ∀ i, HasCompactSupport (f i)
  adjacent : ∀ i, 0 < ord i → ord i < m → ∃ (a b : J) (v : X),
    ord a = ord i - 1 ∧ ord b = ord i + 1 ∧
    (∀ x, fderiv ℝ (f a) x v = f i x) ∧ (∀ x, fderiv ℝ (f i) x v = f b x)

namespace Family
variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
  {m : ℕ} (T : Family X J m) (B H : ℝ)

def scaled (i : J) := normalized (level m B H (T.ord i)) (T.f i)
def score (i : J) := if T.ord i = 0 then 0 else moment μ (power m (T.ord i)) (T.scaled B H i)

variable {B H}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma low_scaled (hb : 0 < B) (H : ℝ) (hl : ∀ i, T.ord i = 0 → ∀ x, |T.f i x| ≤ B)
    {i : J} (hi : T.ord i = 0) (x : X) : |T.scaled B H i x| ≤ 1 := by
  unfold scaled normalized
  rw [hi, level_zero,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hb)]
  exact (mul_le_mul_of_nonneg_left (hl i hi x) (by positivity)).trans_eq (inv_mul_cancel₀ hb.ne')

lemma peak (hm : 0 < m) (hb : 0 < B) (hh : 0 < H)
    (hl : ∀ i, T.ord i = 0 → ∀ x, |T.f i x| ≤ B)
    (hu : ∀ i, T.ord i = m → moment μ 2 (T.f i) ≤ H^2)
    (i : J) (hi : ∀ a, T.score μ B H a ≤ T.score μ B H i) :
    T.score μ B H i ≤ 1 := by
  by_cases hz : T.ord i = 0
  · simp [score,hz]
  have hj : 0 < T.ord i := Nat.pos_of_ne_zero hz
  by_cases ht : T.ord i = m
  · have h := hu i ht
    rw [normalized_moment μ hh 2, Real.rpow_two] at h
    rw [score,ite_eq_right hz,scaled,ht,power_top hm,level_top hm]
    exact le_of_mul_le_mul_left (by simpa using h) (show 0 < H^2 by positivity)
  have hj' : T.ord i < m := lt_of_le_of_ne (T.le i) ht
  obtain ⟨a,b,v,ha,hb',hva,hvb⟩ := T.adjacent i hj hj'
  let A := level m B H (T.ord i) / level m B H (T.ord a)
  let D := level m B H (T.ord b) / level m B H (T.ord i)
  have ha' (x) : fderiv ℝ (T.scaled B H a) x v = A * T.scaled B H i x :=
    normalized_deriv (T.smooth a) hva (level_pos hm hb hh _) x
  have hb'' (x) : fderiv ℝ (T.scaled B H i) x v = D * T.scaled B H b x :=
    normalized_deriv (T.smooth i) hvb (level_pos hm hb hh _) x
  have hd : 0 ≤ D := (div_pos (level_pos hm hb hh _) (level_pos hm hb hh _)).le
  have hs k : ContDiff ℝ ∞ (T.scaled B H k) := normalized_smooth (T.smooth k) _
  have hk k : HasCompactSupport (T.scaled B H k) := normalized_compact (T.compact k) _
  have he := GN.adjacent μ hj hj' hd (hs a) (hs i) (hs b) (hk a) (hk i) (hk b) v
    ha' hb'' (fun hy => T.low_scaled hb H hl (i := a) (by omega))
  let S := T.score μ B H i
  have hS : moment μ (power m (T.ord i)) (T.scaled B H i) = S := by
    simp [S,score,hz]
  have hprev : weight m (T.ord i-1) * moment μ (power m (T.ord i-1)) (T.scaled B H a) ≤
      weight m (T.ord i-1) * S := by
    by_cases h : T.ord a = 0
    · rw [← ha,h]
      simp [weight]
    have h' := hi a
    rw [score,ite_eq_right h,ha] at h'
    exact mul_le_mul_of_nonneg_left h' (weight_nn ..)
  have hnext : moment μ (power m (T.ord i+1)) (T.scaled B H b) ≤ S := by
    have h := hi b
    rw [score,ite_eq_right (by omega : T.ord b ≠ 0),hb'] at h
    exact h
  have hgap : (power m (T.ord i)-1) * D < A := by
    unfold D A
    rw [ha,hb']
    exact strict_gap hj hj' hb hh
  have hc : 0 ≤ (power m (T.ord i)-1) * D :=
    mul_nonneg (by linarith [(interior hj hj').1]) hd
  rw [hS] at he
  have hbound : A*S ≤ (power m (T.ord i)-1)*D*S := by
    apply he.trans
    apply mul_le_mul_of_nonneg_left _ hc
    have hw := congrArg (fun z => z*S) (weights hj hj')
    have h3 := mul_le_mul_of_nonneg_left hnext (weight_nn m (T.ord i+1))
    linarith only [hw,hprev,h3]
  by_contra! hn
  exact (mul_lt_mul_of_pos_right hgap (zero_lt_one.trans hn)).not_ge hbound

theorem interpolation [Finite J] (hm : 0 < m) (hb : 0 < B) (hh : 0 < H)
    (hl : ∀ i, T.ord i = 0 → ∀ x, |T.f i x| ≤ B)
    (hu : ∀ i, T.ord i = m → moment μ 2 (T.f i) ≤ H^2)
    (i : J) (hi : 0 < T.ord i) :
    (moment μ (power m (T.ord i)) (T.f i)) ^ (power m (T.ord i))⁻¹ ≤
      level m B H (T.ord i) := by
  let := Fintype.ofFinite J
  obtain ⟨k,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset J) (T.score μ B H)
    ⟨i, Finset.mem_univ _⟩
  have h := (hmax i (Finset.mem_univ _)).trans
    (T.peak μ hm hb hh hl hu k (fun j => hmax j (Finset.mem_univ _)))
  rw [score, ite_eq_right hi.ne'] at h
  have hp := power_pos hm (T.ord i)
  have hs := level_pos hm hb hh (T.ord i)
  have he : moment μ (power m (T.ord i)) (T.f i) ≤ level m B H (T.ord i)^power m (T.ord i) := by
    rw [normalized_moment μ hs]
    exact mul_le_of_le_one_right (by positivity) h
  exact (rpow_le_rpow (moment_nn ..) he (inv_nonneg.mpr hp.le)).trans_eq
    (rpow_rpow_inv hs.le hp.ne')

end Family
end HaefligerThurston.Factor.GN
