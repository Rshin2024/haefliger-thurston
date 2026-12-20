import AnyProgram
import CollarResult
import TameConjugate

/-! Combining finitely many fixed-order restrictions on the stage scale. -/
noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric
open HaefligerThurston
open scoped ContDiff


def AtScale (p : ℕ → ℝ → Prop) :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ (i : ℕ) (x : ℝ), 0 < x → x * D^(i+1) ≤ 1 → p i x

variable {p q : ℕ → ℝ → Prop}

lemma scale_le {C D x : ℝ} {i : ℕ} (hp : 0 < x) (hc : 1 ≤ C) (h : C ≤ D)
    (hd : x * D^(i+1) ≤ 1) : x * C^(i+1) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hc) h _) hp.le).trans hd

theorem AtScale.and (a : AtScale p) (b : AtScale q) :
    AtScale (fun i x => p i x ∧ q i x) := by
  obtain ⟨C,hc,f⟩ := a
  obtain ⟨D,hd,g⟩ := b
  exact ⟨max C D,hc.trans (le_max_left _ _),fun i x hp h =>
    ⟨f i x hp (scale_le hp hc (le_max_left _ _) h),
      g i x hp (scale_le hp hd (le_max_right _ _) h)⟩⟩

lemma AtScale.map (a : AtScale p) (h : ∀ i x, 0 < x → x ≤ 1 → p i x → q i x) :
    AtScale q := by
  obtain ⟨C,hc,f⟩ := a
  exact ⟨C,hc,fun i x hp he => h i x hp
    ((le_mul_of_one_le_right hp.le (one_le_pow₀ hc)).trans he) (f i x hp he)⟩

lemma small_width (d : ℕ) (K : ℝ) :
    AtScale (fun i x => K * (stageWidth i).val⁻¹^d * x ≤ 1) := by
  have h : 1 ≤ max 1 K := le_max_left _ _
  refine ⟨_,one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    (n:=6*d)),fun i x hp he => ?_⟩
  dsimp only
  rw [mul_comm _ x]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (le_max_right 1 K)
      (pow_nonneg (inv_pos.mpr (stageWidth i).property.1).le _)).trans
      (Post.absorb i d h)) hp.le).trans he

lemma small_price (K : ℝ) : AtScale (fun _ x => K*x ≤ 1) := by
  simpa only [pow_zero,mul_one] using small_width 0 K

lemma small_cut {c : ℝ} (h : 0 < c) : AtScale (fun _ x => x ≤ c) :=
  (small_price c⁻¹).map fun _ _ _ _ e => (inv_mul_le_iff₀ h).mp e |>.trans (by simp)

lemma pay {x K : ℝ} {m n : ℕ} (hp : 0 < x) (hu : x ≤ 1)
    (k : K*x ≤ 1) (e : n < m) : K*x^m ≤ x^n := by
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m)
  rw [h,pow_add,pow_one,←mul_assoc]
  exact (mul_le_of_le_one_left (pow_nonneg hp.le _) k).trans
    (pow_le_pow_of_le_one hp.le hu (by omega))

lemma cheap {x c : ℝ} {m n : ℕ} (hp : 0 < x) (hu : x ≤ 1)
    (k : x ≤ c) (e : n < m) : x^m ≤ c*x^n := by
  exact (pow_le_pow_of_le_one hp.le hu (by omega : n+1 ≤ m)).trans
    (by rw [pow_succ'];exact mul_le_mul_of_nonneg_right k (pow_nonneg hp.le _))

lemma core_big : 3 ≤ (coreDim dim) := by
  simp [coreDim,Factor.Concrete.core,Factor.Geometry.Data.bottom]

lemma core_ge : 1 ≤ (coreDim dim) := le_trans (by decide : 1 ≤ 3) core_big

end HaefligerThurston.Dimension
