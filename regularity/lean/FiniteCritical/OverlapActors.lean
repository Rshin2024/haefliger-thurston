import FiniteCritical.OverlapRows

/-! Common analytic constants for the actual coordinate changes. -/

noncomputable section
namespace Critical.Overlap
open Set Metric Equiv FiniteOrderTools.Rapid
open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {N r : ℕ} {R : ℝ} {g : Fin N → Perm X} {E : Set X}

/-- Fixed actors for (17). Their derivative and displacement hypotheses
are independent of N, θ and the exceptional set. -/
structure Actors (g : Fin N → Perm X) (r : ℕ) (R : ℝ) : Prop where
  fixed : ∀ i, Actor R (g i)
  forward : ∀ i, Size ((g i : X → X) - id) (r+1) (1/32)
  reverse : ∀ i, Size (((g i).symm : X → X) - id) r 1

namespace Actors

lemma regular (a : Actors g r R) (i : Fin N) : ContDiff ℝ r (g i : X → X) :=
  (a.fixed i).regular.of_le (by simp)

lemma back (a : Actors g r R) (i : Fin N) : ContDiff ℝ r ((g i).symm : X → X) :=
  (a.fixed i).back.of_le (by simp)

lemma bilip (a : Actors g r R) (hr : 1 ≤ r) : BiLip g 2 := by
  refine ⟨by norm_num, fun i => lip_two hr (a.regular i) ?_,
    fun i => lip_two hr (a.back i) (a.reverse i)⟩
  exact Calculus.size_mono (a.forward i) (Nat.le_succ r) (by norm_num)

lemma moves (a : Actors g r R) (i : Fin N) (x : X) : dist (g i x) x ≤ 1/32 := by
  rw [dist_eq_norm]
  exact (a.forward i x).value

lemma image_unit (a : Actors g r R) (he : E ⊆ closedBall (0:X) (5/8)) (i : Fin N) :
    g i '' E ⊆ closedBall (0:X) 1 := by
  rintro _ ⟨x,hx,rfl⟩
  exact mem_closedBall.mpr ((dist_triangle _ x _).trans
    ((add_le_add (a.moves i x) (mem_closedBall.mp (he hx))).trans (by norm_num)))

lemma enlarged_unit (a : Actors g r R) (he : E ⊆ closedBall (0:X) (5/8)) :
    enlarge g E ⊆ closedBall (0:X) 1 :=
  enlarge_unit he a.moves

lemma derivative (a : Actors g r R) (i : Fin N) :
    Size (fderiv ℝ (g i : X → X)) r 2 := by
  intro x k hk
  rw [norm_iteratedFDeriv_fderiv]
  have hf : ContDiff ℝ (k+1 : ℕ) (g i : X → X) := (a.fixed i).regular.of_le (by simp)
  have hn := a.forward i x (k+1) (Nat.succ_le_succ hk)
  rw [iteratedFDeriv_sub hf contDiff_id, Pi.sub_apply] at hn
  refine (norm_le_norm_sub_add _ (iteratedFDeriv ℝ (k+1) (id : X → X) x)).trans ?_
  exact (add_le_add hn (id_bound _ (Nat.succ_pos k) x)).trans (by norm_num)

end Actors

def chainFactor (r : ℕ) : ℝ := r.factorial * 2^r

theorem chainFactor_pos (r : ℕ) : 0 < chainFactor r := by
  have hp := Nat.factorial_pos r
  unfold chainFactor
  positivity

theorem comp_unit {f v : X → X} {x : X} {b : ℝ}
    (hf : ContDiff ℝ r f) (hv : ContDiff ℝ r v) (h : At f r (v x) b)
    (k : At (v-id) r x 1) : At (f ∘ v) r x (chainFactor r * b) := by
  refine (Calculus.at_comp hf hv h k).mono le_rfl ?_
  exact le_of_eq (by unfold chainFactor; norm_num; ring)

end Critical.Overlap

