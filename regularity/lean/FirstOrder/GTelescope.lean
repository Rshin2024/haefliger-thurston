import FirstOrder.GStage

/-! # The finite sum at each time level telescopes to the initial class -/
noncomputable section
namespace HTFirst.Time
open FiniteOrderTools.Paths FiniteOrderTools.Paths.Pos
variable {n : ℕ} {I : Type} (p : ℕ)

/-- The vertical primitive at time i and the cycle at the far end of its edge. -/
def step (z v : ℕ → (X n I).A) (i : ℕ) : A n I :=
  V i (v i) + H i (z (i+1))

variable (z v : ℕ → (X n I).A)
    (hz : ∀ i, (X n I).d (z i) = 0)
    (hv : ∀ i, (X n I).d (v i) = z i - z (i+1))

include hz hv in
theorem step_d (i : ℕ) :
    d n I (step z v i) = V i (z i) - V (i+1) (z (i+1)) := by
  rw [step,map_add,d_V,d_H,hv,hz,map_zero,map_sub]
  abel

private lemma first_sum (k : ℕ) :
    ∑ i ∈ window 1 k, part n I k (V i (z i)) = V k (z k) := by
  rw [Finset.sum_eq_single_of_mem k (in_window.mpr (Near.self 1 k))]
  · rw [part_V,ite_eq_left rfl]
  intro i _ h
  rw [part_V,ite_eq_right (Ne.symm h)]

private lemma second_sum (k : ℕ) :
    ∑ i ∈ window 1 (k+1), part n I (k+1) (V (i+1) (z (i+1))) = V (k+1) (z (k+1)) := by
  have hk : k ∈ window 1 (k+1) := in_window.mpr ⟨le_rfl,by omega⟩
  rw [Finset.sum_eq_single_of_mem k hk]
  · rw [part_V,ite_eq_left rfl]
  intro i _ h
  rw [part_V,ite_eq_right (by omega)]

include hz hv in
theorem telescopes :
    (stage n I p).raw (step z v) = Stage.initial (V 0 (z 0)) := by
  funext k
  rw [Stage.raw_eval]
  change ∑ i ∈ window 1 k, part n I k (d n I (step z v i)) = _
  simp only [step_d z v hz hv,map_sub,Finset.sum_sub_distrib,first_sum]
  cases k with
  | zero =>
    have e : ∑ i ∈ window 1 0, part n I 0 (V (i+1) (z (i+1))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [part_V,ite_eq_right (by omega)]
    rw [e,sub_zero,Stage.initial,ite_eq_left rfl]
  | succ k => rw [second_sum,sub_self,Stage.initial,ite_eq_right (Nat.succ_ne_zero _)]

end HTFirst.Time
