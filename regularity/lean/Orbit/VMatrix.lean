import Orbit.VMatrixBase
import Orbit.VPoly
import Orbit.VMass

/-! Closure of compatible orbit matrices under composition, Gram products
and the powers of the residual used in the column selection. -/

noncomputable section
namespace HTOrbit.V
open scoped Classical

variable {G J : Type} [Group G] [Countable G] {s : Space G}
    {U : ∀ x : s.X, H (s.O x) →L[ℝ] H (J × s.O x)}
    {P Q : ∀ x : s.X, H (s.O x) →L[ℝ] H (s.O x)}

theorem Square.comp (hP : Square s P) (hQ : Square s Q) :
    Square s (fun x => (P x).comp (Q x)) where
  meas a b := by
    simp only [comp_entry]
    exact s.meas_tsum_real
      (fun x i => entry (P x) (s.rep x a) i * entry (Q x) i (s.rep x b))
      fun g => (hP.meas a g).mul (hQ.meas g b)
  equiv x h a b := by
    rw [comp_entry, comp_entry, ← (s.reb x h).tsum_eq]
    exact tsum_congr fun i => by rw [hP.equiv, hQ.equiv]

theorem Compatible.comp (hU : Compatible s U) (hP : Square s P) :
    Compatible s (fun x => (U x).comp (P x)) where
  meas j a b := by
    simp only [comp_entry]
    exact s.meas_tsum_real
      (fun x i => entry (U x) (j, s.rep x a) i * entry (P x) i (s.rep x b))
      fun g => (hU.meas j a g).mul (hP.meas g b)
  equiv x h j a b := by
    rw [comp_entry, comp_entry, ← (s.reb x h).tsum_eq]
    exact tsum_congr fun i => by rw [hU.equiv, hP.equiv]

private theorem one_entry {ι : Type} (a b : ι) :
    entry (1 : H ι →L[ℝ] H ι) a b = if a = b then 1 else 0 :=
  δ_apply b a

theorem Square.one (s : Space G) :
    Square s (fun x => (1 : H (s.O x) →L[ℝ] H (s.O x))) where
  meas a b := by
    simp only [one_entry, s.rep_eq]
    exact Measurable.ite (s.tie_meas a b) measurable_const measurable_const
  equiv x h a b := by
    by_cases ha : a = b <;> simp [one_entry, ha]

private theorem sub_entry {ι : Type} (A B : H ι →L[ℝ] H ι) (a b : ι) :
    entry (A - B) a b = entry A a b - entry B a b := rfl

theorem Square.sub (hP : Square s P) (hQ : Square s Q) :
    Square s (fun x => P x - Q x) where
  meas a b := by
    simp only [sub_entry]
    exact (hP.meas a b).sub (hQ.meas a b)
  equiv x h a b := by
    rw [sub_entry, sub_entry, hP.equiv, hQ.equiv]

private theorem gram_entry {ι : Type} (A : H ι →L[ℝ] H (J × ι)) (a b : ι) :
    entry ((ContinuousLinearMap.adjoint A).comp A) a b =
      ∑' j : J, ∑' i : ι, entry A (j,i) a * entry A (j,i) b := by
  rw [comp_entry, (comp_summable (ContinuousLinearMap.adjoint A) A a b).tsum_prod]
  simp only [adj_entry]

theorem Compatible.gram [Countable J] (hU : Compatible s U) :
    Square s (fun x => (ContinuousLinearMap.adjoint (U x)).comp (U x)) where
  meas a b := by
    simp only [gram_entry]
    apply Measurable.tsum
    intro j
    exact s.meas_tsum_real
      (fun x i => entry (U x) (j, i) (s.rep x a) * entry (U x) (j, i) (s.rep x b))
      fun g => (hU.meas j g a).mul (hU.meas j g b)
  equiv x h a b := by
    rw [gram_entry, gram_entry]
    refine tsum_congr fun j => ?_
    rw [← (s.reb x h).tsum_eq]
    exact tsum_congr fun i => by rw [hU.equiv, hU.equiv]

theorem Compatible.residual [Countable J] (hU : Compatible s U) :
    Square s (fun x => rest (U x)) :=
  (Square.one s).sub hU.gram

theorem Compatible.iterate [Countable J] (hU : Compatible s U) (k : ℕ) :
    Square s (fun x => HTOrbit.V.iterate (U x) k) := by
  induction k with
  | zero =>
    simp only [iterate_zero]
    exact Square.one s
  | succ k ih =>
    simp only [HTOrbit.V.iterate, pow_succ']
    exact hU.residual.comp ih

end HTOrbit.V

