import HigherRealTorusFilter

/-! Uniform local compact extensions, centered at arbitrary points.
The averaging operator on the compact extension agrees with the
original one on a neighborhood of the center. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Metric Filter Post Rapid
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι] {F : Space ι → Space ι} {r : ℕ} {B : ℝ}

def β (ι : Type) [Fintype ι] : ContDiffBump (0:Space ι) := ⟨2,3,by norm_num,by norm_num⟩

def window (x : Space ι) (y : Space ι) := β ι (y-x)
def truncated (x : Space ι) (F : Space ι → Space ι) := window x • F

lemma window_smooth (x : Space ι) : ContDiff ℝ ∞ (window x) :=
  (β ι).contDiff.comp (contDiff_id.sub contDiff_const)

lemma trunc_smooth (x : Space ι) (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (truncated x F) :=
  (window_smooth x).smul hf

lemma trunc_near (x : Space ι) (F : Space ι → Space ι) {y : Space ι} (h : dist y x ≤ 2) :
    truncated x F y = F y := by
  have h₁ : window x y = 1 := (β ι).one_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr (by rw [dist_eq_norm] at h;exact h))
  change window x y • F y = _;rw [h₁,one_smul]

lemma trunc_germ (x : Space ι) (F : Space ι → Space ι) : truncated x F =ᶠ[𝓝 x] F := by
  filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ)<2)] with y hy
  exact trunc_near x F (mem_ball.mp hy).le

lemma trunc_filter (P : Post.Device (Space ι)) (m : ℕ) (u : Width.Param)
    (x : Space ι) (F : Space ι → Space ι) :
    P.filterMap m u (truncated x F) =ᶠ[𝓝 x] P.filterMap m u F := by
  filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy
  apply P.filter_local
  intro z hz
  exact trunc_near _ _ (by linarith [mem_ball.mp hy,dist_triangle z y x])

lemma trunc_within (x : Space ι) (F : Space ι → Space ι) :
    Within (truncated x F) (3+‖x‖) := by
  intro y hy
  have he : window x y = 0 := (β ι).zero_of_le_dist (by
    rw [dist_zero_right]
    change (3:ℝ) ≤ ‖y-x‖
    linarith [norm_le_norm_sub_add y x])
  change window x y • F y = _;rw [he,zero_smul]

lemma β_bound (ι : Type) [Fintype ι] (r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k ≤ r, ∀ x y : Space ι,
      ‖iteratedFDeriv ℝ k (window x) y‖ ≤ A := by
  choose a ha using fun k : ℕ =>
    ((β ι).hasCompactSupport.iteratedFDeriv (𝕜:=ℝ) k).exists_bound_of_continuous
      ((β ι).contDiff.continuous_iteratedFDeriv (by simp : (k : WithTop ℕ∞) ≤ ∞))
  have a₀ (k) : 0 ≤ a k := (norm_nonneg _).trans (ha k 0)
  refine ⟨∑ k ∈ Finset.range (r+1), a k,Finset.sum_nonneg (fun _ _ => a₀ _),?_⟩
  intro k hk x y
  unfold window
  rw [iteratedFDeriv_comp_sub]
  exact (ha k _).trans (Finset.single_le_sum (f:=a) (fun _ _ => a₀ _)
    (Finset.mem_range.mpr (by omega)))

def clipCost (ι : Type) [Fintype ι] (r : ℕ) := 2^r * (β_bound ι r).choose
lemma clip_nn (ι : Type) [Fintype ι] (r : ℕ) : 0 ≤ clipCost ι r :=
  mul_nonneg (by positivity) (β_bound ι r).choose_spec.1

lemma trunc_size (x : Space ι) (hf : ContDiff ℝ ∞ F) (h : Size F r B) :
    Size (truncated x F) r (clipCost ι r*B) := by
  intro y i hi
  have hA := (β_bound ι r).choose_spec
  apply (norm_iteratedFDeriv_smul_le (n:=i) (window_smooth x) hf y (by simp)).trans
  have e : (∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)) ≤ 2^r := by
    rw [← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hi
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e hA.1) h.nonneg)
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hA.2 j (by omega) x y) (by positivity))
    (h y _ (by omega)) (norm_nonneg _) (mul_nonneg (by positivity) hA.1)

end HaefligerThurston.TorusCalc
