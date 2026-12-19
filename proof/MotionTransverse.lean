import MotionQuotient

/-! Uniform isotopy estimates pass to an arbitrary uniformly
bounded family of splittings with a first direction. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

namespace Charts
variable (q : Charts I E F) {i : I} {g : Equiv.Perm E}
variable {x : I → ℝ → Equiv.Perm E}

lemma transverse_jets {G : I → ℝ × E → E}
    (k : ∀ R : ℝ, 0≤R → Jets a.val (fun _ => Icc (0:ℝ) 1 ×ˢ closedBall (0:E) R) G)
    (R : ℝ) (h : 0≤R) :
    Jets a.val (fun _ => Icc (0:ℝ) 1 ×ˢ closedBall (0:F) R)
      (fun i z => q.leave i (G i (z.1,q.enter i z.2))) := by
  let U := fun _ : I => Icc (0:ℝ) 1 ×ˢ closedBall (0:F) R
  have e := (Jets.identity a.val U).post q.pre (q.moderate a q.pre_norm)
  have b : ∀ i, MapsTo (fun x => q.pre i (id x)) (U i)
      (Icc (0:ℝ) 1 ×ˢ closedBall (0:E) (q.C*R)) := by
    intro i z hz
    refine ⟨hz.1,mem_closedBall_zero_iff.mpr ?_⟩
    exact ((q.enter i).le_of_opNorm_le (q.enter_norm i) _).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz.2) q.nn)
  exact ((k _ (mul_nonneg q.nn h)).comp e (fun i => (a.positive i).le) b).post
    q.leave (q.moderate a q.leave_norm)

theorem transverse (k : Passive a x) (e : ∀ i t, q.commutes i (x i t)) :
    Passive a (fun i t => quotient (e i t)) := by
  refine ⟨?_,?_,q.transverse_jets k.forward,q.transverse_jets k.inverse⟩
  · intro i
    apply Equiv.ext
    intro z
    change q.leave i (x i 0 (q.enter i z))=z
    rw [k.start]
    exact q.recovers i z
  · intro R h
    obtain ⟨S,g,u⟩ := k.image _ (mul_nonneg q.nn h)
    refine ⟨q.C*S,mul_nonneg q.nn g,?_⟩
    intro i t ht y hy
    have w := u i t ht (q.enter i y)
      (((q.enter i).le_of_opNorm_le (q.enter_norm i) _).trans
        (mul_le_mul_of_nonneg_left hy q.nn))
    exact ((q.leave i).le_of_opNorm_le (q.leave_norm i) _).trans
      (mul_le_mul_of_nonneg_left w q.nn)

end Charts
end HaefligerThurston.Motion
