import FirstOrder.LGlobal
import FirstOrder.LRows
import FirstOrder.LHat
import FirstOrder.LScale

/-!
# Cutoff similarities on a whole row or on disjoint reserves

The same constant controls the value and the full spacetime derivative
at every positive scale up to four. The allowed displacement ratios are
chosen before the row set and its occupied slots.
-/
noncomputable section
namespace HTFirst.Local
open FiniteTransport Filter Metric

theorem local_motion {n : ℕ} {K : ℝ} (H : Template n K) (hK : 0 < K) :
    LocalMotion n ((1/2)/K) := by
  intro I T active c v B α sep ok decay
  let f := fun i t => H.f (c i t) (v i t) (B i t) (α i t)
  have hp (i t) (h : active i t) : 0 < B i t := (ok i t h).1
  have size (i t) (h : active i t) : Jets (f i t) (K * |α i t - 1|) :=
    H.bound _ _ _ _ (hp i t h) ((ok i t h).2.1.trans (by norm_num)) (ok i t h).2.2.2.1
  have bound (i t) (h : active i t) : Jets (f i t) (1/2) :=
    (size i t h).mono (scale_le hK (ok i t h).2.2.2.2.2)
  have small (ε : ℝ) (he : 0 < ε) : ∀ᶠ z : I × T in cofinite,
      active z.1 z.2 → Jets (f z.1 z.2) ε :=
    (decay _ (div_pos he hK)).mono fun z hz h => (size z.1 z.2 h).mono (scale_le hK (hz h))
  obtain ⟨U,hU⟩ := gather active c B f sep (fun i t h => (ok i t h).2.2.1)
    (fun i t h => H.regular _ _ _ _ (hp i t h))
    (fun i t h => H.start _ _ _ _ (hp i t h))
    (fun i t h => H.off _ _ _ _ (hp i t h)) bound small
  obtain ⟨A,hA⟩ := realize U
  refine ⟨A,?_⟩
  intro i t h x hx
  have hfull := closedBall_subset_closedBall (half_le_self (hp i t h).le) hx
  rw [Actor.toPerm,hA,hU i t h _ _ hfull]
  exact H.inner _ _ _ _ (hp i t h) _ hx

theorem actors (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ GlobalMotion n δ ∧ LocalMotion n δ := by
  obtain ⟨K,hK,⟨H⟩⟩ := hat n
  obtain ⟨P⟩ := scale_hat hK H
  have hp : 0 < 4*K := by linarith
  exact ⟨(1/2)/(4*K),by positivity,global_motion P hp,local_motion P hp⟩

#print axioms actors
end HTFirst.Local
