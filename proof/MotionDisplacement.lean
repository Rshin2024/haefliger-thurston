import MotionClock

/-! Joint displacement of a slowed perturbation. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

open ContinuousLinearMap

def proj (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousLinearMap.snd ℝ ℝ E

def put (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousLinearMap.inr ℝ ℝ E

def wide (g : E→E) := put E ∘ g ∘ proj E

def slow (b : ℝ) (g : E→E) := clock E b • wide g

lemma proj_norm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖proj E‖≤1 :=
  opNorm_le_bound _ zero_le_one (fun x => (norm_snd_le x).trans_eq (one_mul _).symm)

lemma put_norm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖put E‖≤1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  change ‖((0:ℝ),x)‖ ≤ 1*‖x‖
  simp

lemma wide_bound (v : Bounded u) : Bounded (fun i => wide (u i)) :=
  (v.pre (L:=fun _ => proj E) le_rfl (fun _ => proj_norm _)).post
    (L:=fun _ => put E) zero_le_one (fun _ => put_norm _)

lemma slow_bound (a : 1≤b) (v : Bounded u) : Bounded (fun i => slow b (u i)) := by
  have e := wide_bound v
  refine ⟨fun i => (clock_smooth _ _).smul (e.smooth i),?_⟩
  intro n
  obtain ⟨c,r,h⟩ := clock_bounded E a n
  obtain ⟨d,s,g⟩ := e.estimate n
  exact ⟨_,mul_nonneg (mul_nonneg (by positivity) r) s,
    fun i => Fourier.Gauge.scalar_size (clock_smooth E b) (e.smooth i) h (g i)⟩

lemma wide_first (v : Bounded u) (d : ∀ i x, ‖fderiv ℝ (u i) x‖≤1/8)
    (i : I) (x : ℝ × E) : ‖fderiv ℝ (wide (u i)) x‖ ≤ 1/8 := by
  have e := (v.smooth i).differentiable (by simp)
  rw [wide, fderiv_comp _ (put E).differentiableAt ((e _).comp _ (proj E).differentiableAt),
    fderiv_comp _ (e _) (proj E).differentiableAt,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.fderiv]
  exact (opNorm_comp_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (put_norm _)).trans
    ((opNorm_comp_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (proj_norm _)).trans (d _ _))))

end HaefligerThurston.Motion
