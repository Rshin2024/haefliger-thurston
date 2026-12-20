import MotionChoose

/-! Orientation and both operator norms for the change between two
unrelated charts, including any positive linear ratio. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

open Smooth Fourier Fourier.Slot
open Module
variable {ι : Type} [Fintype ι]


variable {o : ι} {q : Charts I (Space ι) F}

variable {q' : Charts I (Space ι) F} {e : Space ι ≃L[ℝ] ℝ × F}
    {L : I → Space ι ≃L[ℝ] Space ι}

def ratio (q q' : Charts I (Space ι) F) (L : I → Space ι ≃L[ℝ] Space ι) (i : I) :=
  ((q.frame i).symm.trans (L i)).trans (q'.frame i)

lemma ratio_positive (h : Positive q e) (k : Positive q' e)
    (p : ∀ i, 0 < det (L i)) (i : I) : 0 < det (ratio q q' L i) := by
  let x := (q.frame i).trans e.symm
  let y := (q'.frame i).trans e.symm
  let b := (x.symm.trans (L i)).trans y
  have g : ratio q q' L i = (e.symm.trans b).trans e := by
    apply ContinuousLinearEquiv.ext
    funext z
    simp [ratio,b,x,y]
  rw [g,det_change]
  dsimp only [b]
  rw [det_mul,det_mul]
  exact mul_pos (k _) (mul_pos (p _) (det_symm _ (h _)))

lemma ratio_bound (q q' : Charts I (Space ι) F) (h : 0≤b)
    (r : ∀ i, ‖(L i).toContinuousLinearMap‖ ≤ b) (i : I) :
    ‖(ratio q q' L i).toContinuousLinearMap‖ ≤ q'.C*(b*q.C) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg q'.nn (mul_nonneg h q.nn))
  intro z
  rw [mul_assoc,mul_assoc]
  exact ((q'.frame i).toContinuousLinearMap.le_of_opNorm_le (q'.out _) _).trans
    (mul_le_mul_of_nonneg_left (((L i).toContinuousLinearMap.le_of_opNorm_le (r i) _).trans
      (mul_le_mul_of_nonneg_left ((q.frame i).symm.toContinuousLinearMap.le_of_opNorm_le
        (q.back i) _) h)) q'.nn)

lemma oriented (h : Positive q e) (k : Positive q' e) (p : ∀ i, 0<det (L i))
    (u : 0≤b) (z : ∀ i, ‖(L i).toContinuousLinearMap‖ ≤ b ∧
      ‖(L i).symm.toContinuousLinearMap‖ ≤ b) (a : Weight I) :
    Oriented a (ratio q q' L) :=
  ⟨ratio_positive h k p,⟨fun _ => norm_nonneg _,
    (Assembly.Rates.Cost.constant _ _ (mul_nonneg q'.nn (mul_nonneg u q.nn))).smaller
      (ratio_bound q q' u (L:=L) (fun i => (z i).1))⟩,
    ⟨fun _ => norm_nonneg _,
      (Assembly.Rates.Cost.constant _ _ (mul_nonneg q.nn (mul_nonneg u q'.nn))).smaller
        (ratio_bound q' q (L:=fun i => (L i).symm) u (fun i => (z i).2))⟩⟩

end HaefligerThurston.Motion
