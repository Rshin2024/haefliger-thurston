import FiniteCritical.Iterate
import FiniteCritical.PackBridge
import FiniteCritical.Transfer

/-! # Uniform bounds on input letters, tails, and actor conjugates -/
noncomputable section
namespace Critical
open Equiv Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℕ} {R C : ℝ} {ι : Type*}

def scale (B ε : ℝ) (j : ℕ) := B * ε * (1/2:ℝ)^j

lemma scale_mono {B B' ε : ℝ} (h : B ≤ B') (he : 0 ≤ ε) (j : ℕ) :
    scale B ε j ≤ scale B' ε j := by unfold scale; gcongr

lemma scale_nonneg {B ε : ℝ} (h : 0 ≤ B) (he : 0 ≤ ε) (j : ℕ) :
    0 ≤ scale B ε j := by unfold scale; positivity

lemma scale_le {B ε : ℝ} (h : 0 ≤ B) (he : 0 ≤ ε) (j : ℕ) :
    scale B ε j ≤ B * ε := half_le (mul_nonneg h he) j

lemma scale_succ {B ε : ℝ} (h : 0 ≤ B) (he : 0 ≤ ε) (j : ℕ) :
    scale B ε (j+1) ≤ scale B ε j := by
  unfold scale
  rw [pow_succ,← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

lemma scale_mul (B C ε : ℝ) (j : ℕ) :
    scale (B*C) ε j = B * scale C ε j := by simp only [scale,mul_assoc]

/-- All letters in a correction are measured at the same scale. -/
structure Aligned (r : ℕ) (R C ε : ℝ) (A : ι → Perm E)
    (y : ℕ → Perm E) (u v : ℕ → ι → Perm E) : Prop where
  cap : ∀ j, Small r R (scale C ε j) (y j)
  first : ∀ j i, Small r R (scale C ε j) (u j i)
  rest : ∀ j i, Small r R (scale C ε j) (v j i)
  push_first : ∀ j i, Small r R (scale C ε j) (A i * u j i * (A i)⁻¹)
  push_rest : ∀ j i, Small r R (scale C ε j) (A i * v j i * (A i)⁻¹)
  col : ∀ j i, v j i = u j i * v (j+1) i

theorem align [FiniteDimensional ℝ E] [Nontrivial E] (hr : 1 ≤ r)
    (hR : 1 ≤ R) (hc : 1 ≤ C) (F : List (Perm E)) (hF : ∀ g ∈ F, Actor R g) :
    ∃ B d : ℝ, 1 ≤ B ∧ 0 < d ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ d →
      ∀ (y : ℕ → Perm E) (b : ℕ → Fin F.length → Perm E),
        (∀ j, Small r 1 (ε * (1/2)^j) (y j)) →
        (∀ j i, Small r R (C * ε * (1/2)^j) (b j i)) →
        ∃ v, Aligned r R B ε F.get y b v := by
  obtain ⟨D,hd,transfer⟩ := Actor.list_bound r F hF
  let K := max C (Pack.factor r * C)
  have kp := hc.trans (le_max_left C (Pack.factor r * C))
  have hk : 0 < K := zero_lt_one.trans_le kp
  have cp : 0 < C := zero_lt_one.trans_le hc
  refine ⟨D*K,min (Pack.threshold r / C) (1/K),one_le_mul_of_one_le_of_one_le hd kp,
    lt_min (div_pos (Pack.threshold_pos _) cp) (by positivity),?_⟩
  intro ε he hε y b hy hb
  have hcol : C * ε ≤ Pack.threshold r := by
    rw [mul_comm]
    exact (le_div_iff₀ cp).mp (le_min_iff.mp hε).1
  have hcap : K*ε ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp (le_min_iff.mp hε).2
  choose v hv bv using fun i => Pack.columns hr (mul_pos cp he).le hcol (fun j => hb j i)
  have val : K ≤ D*K := le_mul_of_one_le_left hk.le hd
  have first (j i) : Small r R (scale K ε j) (b j i) :=
    (hb j i).mono le_rfl (scale_mono (le_max_left ..) he.le j)
  have rest (j i) : Small r R (scale K ε j) (v i j) := by
    apply (bv i j).mono le_rfl
    rw [← mul_assoc (Pack.factor r) C ε]
    exact scale_mono (le_max_right ..) he.le j
  refine ⟨fun j i => v i j,?_,?_,?_,?_,?_,fun j i => hv i j⟩
  · intro j
    exact (hy j).mono hR (by simpa [scale] using scale_mono (kp.trans val) he.le j)
  · exact fun j i => (first j i).mono le_rfl (scale_mono val he.le j)
  · exact fun j i => (rest j i).mono le_rfl (scale_mono val he.le j)
  · intro j i
    rw [scale_mul]
    exact transfer _ (F.get_mem i) _ ((scale_le hk.le he.le j).trans hcap) _ (first j i)
  · intro j i
    rw [scale_mul]
    exact transfer _ (F.get_mem i) _ ((scale_le hk.le he.le j).trans hcap) _ (rest j i)

end Critical
