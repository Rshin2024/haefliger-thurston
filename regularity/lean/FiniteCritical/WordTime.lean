import FiniteCritical.WordDisplace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Time subdivision and a uniform bound for the products of translates

Here K controls both directions of the cutoff translation step. B is
a common bound for conjugation by the finite list of smooth actors.
The number of factors in each product can diverge as the input shrinks.
-/

noncomputable section
namespace Critical.Word

open Equiv Metric

def splitCost (r : ℕ) (K B : ℝ) : ℝ := max (B*K) (3*letterCost r*B)

theorem splitCost_ge {K B : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) (r : ℕ) :
    K ≤ splitCost r K B :=
  (le_mul_of_one_le_left (zero_le_one.trans hK) hB).trans (le_max_left _ _)

/-- The scalar choice m = n+1 = ceil(1/sqrt ε). The third and fourth
inequalities bound the root and the entire train respectively. -/
theorem split_time {K B ε : ℝ} (r : ℕ) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (he : 0 < ε) (hc : ε ≤ (1 / splitCost r K B)^2) :
    ∃ n : ℕ, let m := ((n+1 : ℕ) : ℝ)
      K ≤ m ∧ ε ≤ 1 ∧ B*(K/m) ≤ splitCost r K B * √ε ∧
      (m+1)*letterCost r*(B*ε) ≤ splitCost r K B * √ε ∧ splitCost r K B * √ε ≤ 1 := by
  let C := splitCost r K B
  have hKC : K ≤ C := splitCost_ge hK hB r
  have hC : 1 ≤ C := hK.trans hKC
  have hp := zero_lt_one.trans_le hC
  have hk := zero_lt_one.trans_le hK
  have hb := zero_lt_one.trans_le hB
  have hs : 0 < √ε := Real.sqrt_pos.mpr he
  have hsc : √ε ≤ 1 / C := Real.sqrt_le_iff.mpr ⟨by positivity,hc⟩
  have hu : C * √ε ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hp).mp hsc
  have hs₁ : √ε ≤ 1 := (le_mul_of_one_le_left hs.le hC).trans hu
  have he₁ : ε ≤ 1 := by
    rw [← Real.mul_self_sqrt he.le]
    exact mul_le_one₀ hs₁ hs.le hs₁
  have hk' : K ≤ 1 / √ε :=
    hKC.trans ((le_div_iff₀ hs).mpr hu)
  obtain ⟨n,h⟩ : ∃ n : ℕ, ⌈1 / √ε⌉₊ = n+1 := by
    have hh := (Nat.one_le_ceil_iff (a := 1 / √ε)).mpr (by positivity)
    exact ⟨⌈1 / √ε⌉₊ - 1,by omega⟩
  let m := ((n+1 : ℕ) : ℝ)
  have hlo : 1 / √ε ≤ m := by
    unfold m
    rw [← h]
    exact Nat.le_ceil _
  have hhi : m < 1 / √ε + 1 := by
    unfold m
    rw [← h]
    exact Nat.ceil_lt_add_one (by positivity)
  have hm := hk'.trans hlo
  have hm' := hk.trans_le hm
  have hsmall : 1 / m ≤ √ε :=
    (div_le_iff₀ hm').mpr (by rw [mul_comm]; exact (div_le_iff₀ hs).mp hlo)
  have htotal : (m+1)*√ε ≤ 3 := by
    have hh := mul_le_mul_of_nonneg_right hhi.le hs.le
    rw [add_mul,div_mul_cancel₀ _ hs.ne'] at hh
    linarith
  refine ⟨n,hm,he₁,?_,?_,hu⟩
  · change B*(K/m) ≤ C * √ε
    calc
      _ = B*K*(1/m) := by ring
      _ ≤ C*√ε := mul_le_mul (le_max_left _ _) hsmall (by positivity) hp.le
  · change (m+1)*letterCost r*(B*ε) ≤ C * √ε
    have hL := letter_pos r
    calc
      _ = (m+1)*√ε * (letterCost r * B * √ε) := by
        rw [show (m+1)*√ε * (letterCost r * B * √ε) =
          (m+1)*letterCost r*(B*(√ε*√ε)) by ring,Real.mul_self_sqrt he.le]
      _ ≤ 3 * (letterCost r * B * √ε) := mul_le_mul_of_nonneg_right htotal (by positivity)
      _ = 3*letterCost r*B*√ε := by ring
      _ ≤ C*√ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R δ σ : ℝ} {n r : ℕ} {a b : Perm E}

/-- One estimate for the root, both partial products and the last translate. -/
theorem powerPairs_small (ha : Small r R σ a)
    (h : ∀ j ≤ n+1, Small r R δ (orbit a b j))
    (hl : (((n+1 : ℕ) : ℝ)+1)*letterCost r*δ ≤ σ) (hs : σ ≤ 1) :
    ∀ p ∈ powerPairs a b n, Small r R σ p.1 ∧ Small r R σ p.2 := by
  apply powerPairs_bound ha h
  intro x hx
  exact (small_short (h 0 (Nat.zero_le _)).nonneg (hl.trans hs) hx).mono le_rfl hl

theorem train_small (h : ∀ j ≤ n+1, Small r R δ (orbit a b j))
    (hl : (((n+1 : ℕ) : ℝ)+1)*letterCost r*δ ≤ σ) (hs : σ ≤ 1) :
    Small r R σ (train a b (n+1)) ∧ Small r R σ (tailTrain a b n) := by
  have he (x : Perm E) (hx : Short (Small r R δ) (n+1) x) :=
    (small_short (h 0 (Nat.zero_le _)).nonneg (hl.trans hs) hx).mono le_rfl hl
  exact ⟨he _ (train_short h),he _ ((tailTrain_short h).weaken (Nat.le_succ _))⟩

end Critical.Word
