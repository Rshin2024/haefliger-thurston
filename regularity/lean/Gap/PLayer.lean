import Gap.FData
import Gap.RBase
import Gap.SInterface
import Gap.PScale

/-! Group the outcomes at each denominator by the integral matrix.
Only the near-parabolic outcomes need to be counted. -/
noncomputable section
namespace Gap.P
open Finset

variable {I : Type} [Fintype I] {p j : ℕ} {M : I → Mat ℤ} {X N : ℝ}

def labels (W : WordData p j M X) (u : ℕ) : Finset (Mat ℤ) :=
  (univ.filter fun l => W.v l = u ∧
    |((W.Z l).normalize ((p:ℝ)^u)).delta| < 1/X^240).image W.Z

def weight (W : WordData p j M X) (N : ℝ) (u : ℕ) (l : Fin (2*j) → I) : ℝ :=
  ∑ Z ∈ labels W u,
    if W.v l = u ∧ W.Z l = Z then |trc N (Z.normalize ((p:ℝ)^u))| else 0

theorem labels_good (W : WordData p j M X) (u : ℕ) :
    ∀ Z ∈ labels W u, R.Good X (p^u) Z := by
  intro Z h
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h
  obtain ⟨e,near⟩ := (mem_filter.mp hl).2
  unfold R.Good
  rw [Nat.cast_pow,Nat.cast_pow]
  have b := W.bound l
  rw [e] at b
  exact ⟨by rw [W.det,e,Nat.mul_comm 2 u,pow_mul],b,near⟩

theorem weighted_frequency (W : WordData p j M X) (N : ℝ) (u : ℕ) :
    avg (weight W N u) ≤ X / ((p:ℝ)^j * (p:ℝ)^u) *
      ∑ Z ∈ labels W u, |trc N (Z.normalize ((p:ℝ)^u))| := by
  unfold avg weight
  rw [sum_comm,Finset.sum_div,Finset.mul_sum]
  refine sum_le_sum fun Z _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (W.prob u Z) (abs_nonneg _)

theorem weight_bound (W : WordData p j M X) (hp : 1 ≤ p) (hx : 2 ≤ X)
    (hq : X^800 ≤ (p:ℝ)^j) (hQ : (p:ℝ)^j ≤ X^801)
    (count : NearSum X) (single : R.Scalar X N) (u : ℕ) (hu : u ≤ j) :
    avg (weight W N u) ≤ 2 / X^23 := by
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have h₁ : 1 ≤ p^u := Nat.one_le_pow u p hp
  have h₂ : (p:ℝ)^u ≤ (p:ℝ)^j := pow_le_pow_right₀ hp₁ hu
  have h₃ : ((p^u:ℕ):ℝ) ≤ X^801 := by rw [Nat.cast_pow]; exact h₂.trans hQ
  have hs := count N (p^u) h₁ h₃ single (labels W u) (labels_good W u)
  rw [Nat.cast_pow] at hs
  have hpos : 0 < (p:ℝ) := zero_lt_one.trans_le hp₁
  have hX : 0 < X := lt_of_lt_of_le (by norm_num) hx
  exact (weighted_frequency W N u).trans
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans
      (layer_cost hx hq (pow_pos hpos u) h₂))

end Gap.P
