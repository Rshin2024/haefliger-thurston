import RowsWeights
import RapidLayout
import RapidIndex

/-! A row of rapidly shrinking motions has small partial products.
The partial product itself occurs in the inner argument of the
chain rule. Each individual letter is used once as outer argument. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Assembly
open Filter Real

lemma clock_top : Tendsto clock cofinite atTop := by
  apply wt_top.comp (f:=number)
  apply tendsto_atTop.mpr
  intro k
  apply eventually_cofinite.mpr
  have h := (Set.finite_Iic k).prod ((Set.finite_Iic k).prod (Set.finite_Iic k))
  apply h.subset
  rintro ⟨ν,r,j⟩ h
  change ¬k ≤ ν+r+j at h
  exact ⟨show ν ≤ k by omega,show r ≤ k by omega,show j ≤ k by omega⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

def price (n : ℕ) : ℝ := n.factorial * 2^n
lemma price_pos (n : ℕ) : 0 < price n := by unfold price;positivity

lemma gauge_triangle (g h : Diff E) (n : ℕ) (e : gauge h n ≤ 1) :
    gauge (g*h) n ≤ price n * gauge g n + gauge h n := by
  apply (gauge_le ((gauge_size g n).mul (gauge_size h n))).trans
  apply add_le_add_left
  rw [price,mul_right_comm (n.factorial:ℝ) _ (gauge g n)]
  have a := gauge_nn g n
  have b := gauge_nn h n
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
    (by positivity)

lemma run_bound (n m : ℕ) {a : ℝ} (ha : 0 ≤ a) (f : ℕ → Diff E)
    (h : ∀ j < m, gauge (f j) n ≤ a) (k : (m:ℝ)*price n*a ≤ 1) :
    gauge (run f m) n ≤ (m:ℝ)*price n*a := by
  have hp := price_pos n
  induction m generalizing f with
  | zero => simp [gauge_one]
  | succ m ih =>
    have h' (j) (hj : j < m) := h (j+1) (by omega)
    have u : (m:ℝ)*price n*a ≤ 1 := by
      rw [Nat.cast_succ] at k
      nlinarith [mul_nonneg hp.le ha]
    have v := ih (fun j => f (j+1)) h' u
    rw [run_cons]
    apply (gauge_triangle _ _ n (v.trans u)).trans
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left (h 0 (Nat.zero_lt_succ _)) hp.le]

omit [ProperSpace E] in
lemma run_fixed {f : ℕ → Diff E} {D : Set E} (h : ∀ i, Fixes D (f i)) (n : ℕ) :
    Fixes D (run f n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact ih.mul (h n)

end HaefligerThurston.Rows
