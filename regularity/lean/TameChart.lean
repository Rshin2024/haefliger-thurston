import TameCommon

/-! Conjugating by a chart whose cost may be large. The small map
pays only its own order-n size. The extra derivative falls on the
fixed chart. -/
noncomputable section
namespace HaefligerThurston.Tame
open HaefligerThurston.Rapid

def lowCost (n : ℕ) : ℝ := n.factorial * Rapid.cost n * 2^n * 2^n
lemma lowCost_nn (n : ℕ) : 0 ≤ lowCost n := by
  have h := cost_nonneg n
  unfold lowCost;positivity

lemma cheap_chart (n : ℕ) {A e : ℝ} (ha : 1 ≤ A) (he : 0 ≤ e) (hs : e ≤ 1) :
    loss n A A e ≤ lowCost n * A^(n+2) * e := by
  have c := cost_nonneg n
  have t : 0 ≤ A := by linarith
  have p : (e+1)^n ≤ 2^n := pow_le_pow_left₀ (by positivity) (by linarith) _
  have q : (A+1)^n ≤ (2*A)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ n.factorial*(Rapid.cost n*A*2^n*e)*(2*A)^n := by unfold loss;gcongr
    _ = lowCost n * A^(n+1) * e := by unfold lowCost;rw [mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) (lowCost_nn _)) he

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {g h : Diff E} {n : ℕ}

def chart (g : Diff E) (n : ℕ) := 1 + gauge g (n+1) + gauge g⁻¹ (n+1)
lemma chart_ge (g : Diff E) (n : ℕ) : 1 ≤ chart g n := by
  unfold chart;linarith [gauge_nn g (n+1),gauge_nn g⁻¹ (n+1)]

lemma small_conjugate (g : Diff E) (k : gauge h n ≤ 1) :
    gauge (g*h*g⁻¹) n ≤ lowCost n * (chart g n)^(n+2) * gauge h n := by
  have ha := chart_ge g n
  have p := zero_le_one.trans ha
  have u : gauge g (n+1)+1 ≤ chart g n := by unfold chart;linarith [gauge_nn g⁻¹ (n+1)]
  have v : gauge g⁻¹ (n+1)+1 ≤ chart g n := by unfold chart;linarith [gauge_nn g (n+1)]
  have t := (gauge_size h n).conjugate g isClosed_univ convex_univ
    (fun _ hp => False.elim (hp (Set.mem_univ _))) p p (fun y _ =>
      ((gauge_size g (n+1)).action y).mono le_rfl u)
    (fun _ _ => ((gauge_size g⁻¹ (n+1)).action _).mono le_rfl v)
  exact (gauge_le t).trans (cheap_chart _ ha (gauge_nn _ _) k)

def leftCost (n : ℕ) := chain (n+1)*(cost n + 1)^(n+1) + cost n
def highCost (n : ℕ) := chain (n+1)*leftCost n*2^(n+1)+1

lemma leftCost_nn (n : ℕ) : 0 ≤ leftCost n := by
  have h := chain_ge (n+1)
  have a := cost_ge n
  unfold leftCost;positivity

lemma highCost_nn (n : ℕ) : 0 ≤ highCost n := by
  have h := chain_ge (n+1)
  have a := leftCost_nn n
  unfold highCost;positivity

lemma high_chart (n : ℕ) {A : ℝ} (ha : 1 ≤ A) :
    chain (n+1) * (chain (n+1)*A*(cost n+1)^(n+1)+cost n) * (A+1)^(n+1)+A ≤
    highCost n * A^((n+1)+2) := by
  have p := chain_ge (n+1)
  have q := cost_ge n
  have v := leftCost_nn n
  have l : chain (n+1)*A*(cost n+1)^(n+1)+cost n ≤ leftCost n * A := by
    unfold leftCost
    linarith [le_mul_of_one_le_right (zero_le_one.trans q) ha]
  have r := pow_le_pow_left₀ (by positivity : 0 ≤ A+1) (by linarith : A+1 ≤ 2*A) (n+1)
  have h : A ≤ A^(n+2) := le_self_pow₀ ha (by omega)
  calc
    _ ≤ chain (n+1)*(leftCost n*A)*(2*A)^(n+1)+A^(n+2) := by gcongr
    _ = highCost n * A^(n+2) := by unfold highCost; rw [mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) (highCost_nn _)

end HaefligerThurston.Tame
