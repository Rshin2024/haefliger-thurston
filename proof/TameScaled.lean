import RapidGauge

/-! Chain-rule estimates on a length scale. The kth derivative is
measured in units of t^(-k), where t is positive. -/
noncomputable section
namespace HaefligerThurston.Tame
open HaefligerThurston.Rapid
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t a b : ℝ} {n : ℕ}

def Scaled (t : ℝ) (f : E → F) (n : ℕ) (a : ℝ) :=
  ∀ i ≤ n, ∀ x, t^i * ‖iteratedFDeriv ℝ i f x‖ ≤ a

variable {f g : E → F}
lemma Scaled.nonneg (h : Scaled t f n a) : 0 ≤ a := by
  have r := h 0 (Nat.zero_le _) 0
  rw [pow_zero,one_mul] at r
  exact (norm_nonneg _).trans r

lemma Scaled.val (h : Scaled t f n a) (x : E) : ‖f x‖ ≤ a := by
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le _) x

lemma Scaled.mono (h : Scaled t f n a) {m : ℕ} (le : m ≤ n) (e : a ≤ b) :
    Scaled t f m b := fun i hi x => (h i (hi.trans le) x).trans e

lemma Scaled.next (ht : 0 < t) (h : Scaled t f (n+1) a) :
    Scaled t (fderiv ℝ f) n (a/t) := by
  intro i hi x
  rw [norm_iteratedFDeriv_fderiv,le_div_iff₀ ht,mul_right_comm,←pow_succ]
  exact h _ (by omega) _

lemma Scaled.of_size (ht : 0 ≤ t) (hu : t ≤ 1) (h : Size f n a) : Scaled t f n a := by
  intro i hi x
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht hu)).trans (h x _ hi)

lemma Scaled.add (ht : 0 ≤ t) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : Scaled t f n a) (q : Scaled t g n b) : Scaled t (f+g) n (a+b) := by
  intro i hi x
  rw [iteratedFDeriv_add (hf.of_le (by simp)) (hg.of_le (by simp)),Pi.add_apply]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
  rw [mul_add]
  exact add_le_add (p i hi x) (q i hi x)

lemma Scaled.unscale (ht : 0 < t) (hu : t ≤ 1) (h : Scaled t f n a)
    (d : a ≤ b * t^n) : Size f n b := by
  intro x i hi
  apply le_of_mul_le_mul_right _ (pow_pos ht n)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le hu hi) (norm_nonneg _)).trans
    ((h _ hi x).trans d)

def paired (f : E → E →L[ℝ] F) (g : E → E →L[ℝ] E) (x : E) :=
  ContinuousLinearMap.compL ℝ E E F (f x) (g x)

lemma Scaled.pair (ht : 0 ≤ t) {f : E → E →L[ℝ] F} {g : E → E →L[ℝ] E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : Scaled t f n a) (q : Scaled t g n b) :
    Scaled t (paired f g) n (2^n*a*b) := by
  intro i hi x
  have h := (ContinuousLinearMap.compL ℝ E E F).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    (n:=i) hf hg x (by simp) (ContinuousLinearMap.norm_compL_le ..)
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg ht i)).trans
  have ha := p.nonneg
  have hb := q.nonneg
  have e : (∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)) ≤ 2^n := by
    rw [←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hi
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e ha) hb)
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have k := Finset.mem_range.mp hj
  have v := mul_le_mul (mul_le_mul_of_nonneg_left (p j (by omega) x)
    (show 0 ≤ (i.choose j:ℝ) by positivity)) (q (i-j) (by omega) x)
      (by positivity) (by positivity)
  apply le_trans _ v
  rw [show t^i = t^j*t^(i-j) by rw [←pow_add, Nat.add_sub_of_le (by omega)]]
  exact le_of_eq (by ring)

end HaefligerThurston.Tame
