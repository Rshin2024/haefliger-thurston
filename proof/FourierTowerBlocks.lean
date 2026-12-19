import FourierTowerProduct
/-!
# Partitioning an old word by its derivative budget

Each short block has product gauge at most one. One extra letter
consumes a whole unit of budget together with the preceding block,
so the number of large compositions is uniformly bounded.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real AffinePlot.Sheets
variable {ι : Type} [Fintype ι] {r : ℕ} {a b : ℝ}

lemma cut (l : List (Lifts ι)) (ha : 0≤a) (h : a < total r l) :
    ∃ u g v, l = u ++ g::v ∧ total r u ≤ a ∧ a < total r u + torusGauge g r := by
  induction l generalizing a with
  | nil => exact False.elim (h.not_ge ha)
  | cons g l ih =>
    by_cases hg : a < torusGauge g r
    · exact ⟨[],g,l,rfl,ha,by rw [total_nil,zero_add];exact hg⟩
    have he := le_of_not_gt hg
    rw [total_cons] at h
    obtain ⟨u,b,v,hl,hu,hv⟩ := ih (sub_nonneg.mpr he) (by linarith)
    exact ⟨g::u,b,v,by rw [hl];rfl,by rw [total_cons];linarith,by rw [total_cons];linarith⟩

theorem chunks (ι : Type) [Fintype ι] (r n : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∀ l : List (Lifts ι), boxPrice r*total r l ≤ n → torusGauge l.prod r ≤ C := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,fun l h => ?_⟩
    have e : boxPrice r*total r l ≤ 1 := h.trans (by norm_num)
    exact (block l e).trans e
  | succ n ih =>
    obtain ⟨B,hB,hb⟩ := ih
    let U := cost r ((n+1:ℕ):ℝ) B
    refine ⟨max 1 (cost r 1 U),le_max_left _ _,fun l h => ?_⟩
    by_cases e : boxPrice r*total r l ≤ 1
    · exact ((block l e).trans e).trans (le_max_left _ _)
    have ha := zero_lt_one.trans_le (boxPrice_ge r)
    have q : 1/boxPrice r < total r l := (div_lt_iff₀' ha).mpr (lt_of_not_ge e)
    obtain ⟨u,g,v,rfl,hu,hv⟩ := cut l (by positivity) q
    have h₁ := (le_div_iff₀' ha).mp hu
    have h₂ := (div_lt_iff₀' ha).mp hv
    rw [total_append,total_cons] at h
    have h₃ : torusGauge g r ≤ ((n+1:ℕ):ℝ) := by
      apply le_trans _ h
      exact (le_add_of_nonneg_right (total_nn r v)).trans
        ((le_add_of_nonneg_left (total_nn r u)).trans
          (le_mul_of_one_le_left (add_nonneg (total_nn r u)
            (add_nonneg (Tame.gauge_nn _ _) (total_nn _ _))) (boxPrice_ge _)))
    have h₄ : boxPrice r * total r v ≤ (n:ℝ) := by
      rw [Nat.cast_succ] at h
      linarith
    rw [List.prod_append,List.prod_cons]
    exact (gauge_mul ((block u h₁).trans h₁) (gauge_mul h₃ (hb _ h₄))).trans (le_max_right _ _)

theorem finite_sum_cost (ι : Type) [Fintype ι] (r : ℕ) (B : ℝ) :
    ∃ C : ℝ, 1≤C ∧ ∀ l : List (Lifts ι), total r l ≤ B → torusGauge l.prod r ≤ C := by
  obtain ⟨C,hC,h⟩ := chunks ι r ⌈boxPrice r*B⌉₊
  exact ⟨C,hC,fun l e => h l ((mul_le_mul_of_nonneg_left e
    (zero_le_one.trans (boxPrice_ge r))).trans (Nat.le_ceil _))⟩

end HaefligerThurston.Fourier.Tower
