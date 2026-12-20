import Gap.WCore

/-! Splitting the finite product of scalar averages into its first and remaining coordinates. -/
noncomputable section
namespace Gap.W

variable {n : ℕ}

lemma sum_cons {ι : Type} [Fintype ι] (F : (Fin (n+1) → ι) → ℝ) :
    (∑ i, F i) = ∑ b : ι, ∑ j : Fin n → ι, F (Fin.cons b j) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => ι)) F, Fintype.sum_prod_type]
  rfl

variable {δ e : ℝ} (S : ScalarData δ e)

lemma vv_cons (l : S.J) (j : Fin n → S.J) (t : ℝ) (y : X n) :
    vv S (Fin.cons l j) (Fin.cons t y) = v S l t * vv S j y := by
  unfold vv
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma trf_cons (f : X (n+1) → ℝ) (t : ℝ) (y : X n) :
    trf S (n+1) f (Fin.cons t y) = line S (fun s => rest S f s y) t := by
  simp only [trf, line, rest]
  rw [sum_cons]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : (fun k : Fin (n+1) => raw (S.A (Fin.cons (α := fun _ => S.I) b j k)) (Fin.cons (α := fun _ => ℝ) t y k)) =
      Fin.cons (α := fun _ => ℝ) (raw (S.A b) t) (fun k => raw (S.A (j k)) (y k)) := by
    funext k
    cases k using Fin.cases <;> simp
  rw [h, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

end Gap.W
