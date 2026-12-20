import TransportCore.AssemblyIrrational

/-!
# Disjoint lanes and explicit bounded steps

For old address q reserve the middle third of (1/(q+2),1/(q+1)).
The inverse clearance and the number of steps are bounded by a fixed
polynomial in q+2, independently of every other path in the family.
-/

namespace FiniteOrderTools.Assembly.Address
noncomputable section
open Real

def budget (q : ℕ) := 3*(q+1)*(q+2)
def width (q : ℕ) : ℝ := 1/(budget q : ℝ)
def lo (q : ℕ) : ℝ := 1/((q:ℝ)+2) + width q
def hi (q : ℕ) : ℝ := 1/((q:ℝ)+1) - width q

lemma budget_pos (q : ℕ) : 0 < budget q := by unfold budget; positivity

lemma width_pos (q : ℕ) : 0 < width q :=
  one_div_pos.mpr (Nat.cast_pos.mpr (budget_pos q))

lemma interval (q : ℕ) : hi q - lo q = width q := by
  unfold hi lo width budget
  push_cast
  field_simp
  ring

theorem reach (q : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 5*budget q*budget q ∧ lo q ≤ Int.fract ((m : ℝ)*√2)
      ∧ Int.fract ((m : ℝ)*√2) ≤ hi q := by
  apply net (budget_pos q)
  · unfold lo
    exact add_pos (by positivity) (width_pos q)
  · have b := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (by linarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)] : (1:ℝ) ≤ q+1)
    unfold hi
    linarith [width_pos q]
  · rw [interval,width]
    exact one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (budget_pos q)) (by linarith)

def index (q : ℕ) := (reach q).choose

def lane (q : ℕ) := Int.fract ((index q : ℝ)*√2)

lemma index_le (q : ℕ) : index q ≤ 5*budget q*budget q := (reach q).choose_spec.2.1

lemma between (q : ℕ) : lo q ≤ lane q ∧ lane q ≤ hi q := (reach q).choose_spec.2.2

lemma margin (q : ℕ) : width q ≤ lane q ∧ lane q + width q ≤ 1 := by
  obtain ⟨a,b⟩ := between q
  unfold lo at a
  unfold hi at b
  have p : 0 < 1/((q : ℝ)+2) := by positivity
  have u := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (by linarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)] : (1:ℝ) ≤ q+1)
  constructor <;> linarith

lemma lane_gap {q r : ℕ} (h : q < r) : width q + width r ≤ lane q - lane r := by
  have a := (between q).1
  have b := (between r).2
  unfold lo at a
  unfold hi at b
  have u : (q : ℝ) + 2 ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : q+2 ≤ r+1)
  linarith [one_div_le_one_div_of_le (by positivity) u]

/-- Uniform clearance at q holds even against much larger addresses. -/
theorem apart {q r m n : ℕ} (h : q ≠ r ∨ m ≠ n) :
    width q ≤ |((m : ℝ) + lane q) - ((n : ℝ) + lane r)| := by
  rcases lt_trichotomy m n with e | e | e
  · have c : (m : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast e
    apply le_trans _ (neg_le_abs _)
    linarith [(margin q).2,(margin r).1,width_pos r]
  · subst n
    rcases (h.resolve_right (not_not.mpr rfl)).lt_or_gt with e|e
    · exact le_trans (by linarith [lane_gap e,width_pos r]) (le_abs_self _)
    · exact le_trans (by linarith [lane_gap e,width_pos r]) (neg_le_abs _)
  · have c : (n : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast e
    apply le_trans _ (le_abs_self _)
    linarith [(margin q).1,(margin r).2,width_pos r]

def turn (j : ℕ) := ⌈(j:ℝ) / √2⌉₊

def walk (j : ℕ) : ℝ := (turn j : ℝ)*√2 - j

def count (q : ℕ) : ℕ := ⌊(index q : ℝ)*√2⌋₊

lemma turn_le (j : ℕ) : turn j ≤ j :=
  Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) root.1.le)

lemma walk_bound (j : ℕ) : 0 ≤ walk j ∧ walk j < √2 := by
  have u : (j : ℝ) ≤ (turn j : ℝ) * √2 :=
    (div_le_iff₀ (by positivity : (0:ℝ) < √2)).mp (Nat.le_ceil _)
  have v := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (by positivity : (0:ℝ) ≤ (j:ℝ)/√2)) (by positivity : (0:ℝ) < √2)
  rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul] at v
  exact ⟨sub_nonneg.mpr u,sub_lt_iff_lt_add'.mpr v⟩

@[simp] lemma walk_zero : walk 0 = 0 := by simp [walk,turn]

lemma walk_step (j : ℕ) :
    walk (j+1) - walk j = √2-1 ∨ walk (j+1) - walk j = -1 := by
  have a : turn j ≤ turn (j+1) := Nat.ceil_mono
    (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity : (0:ℝ) ≤ √2))
  have b : turn (j+1) ≤ turn j + 1 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ (by positivity : (0:ℝ) < √2)]
    push_cast
    have t := (walk_bound j).1
    unfold walk at t
    linarith [root.1]
  unfold walk
  rcases (show turn (j+1) = turn j + 1 ∨ turn (j+1) = turn j by omega) with h | h
  · left; rw [h]; push_cast; ring
  · right; rw [h]; push_cast; ring

lemma count_bound (q : ℕ) : count q ≤ 10*budget q*budget q := by
  have h : (count q : ℝ) ≤ (index q : ℝ)*√2 := Nat.floor_le (by positivity)
  have b : (index q : ℝ)*√2 ≤ (index q : ℝ)*2 :=
    mul_le_mul_of_nonneg_left root.2.le (Nat.cast_nonneg _)
  have c : count q ≤ index q*2 := by exact_mod_cast h.trans b
  have d := index_le q
  nlinarith

@[simp] lemma endpoint (q : ℕ) : walk (count q) = lane q := by
  have n : (0:ℝ) ≤ (index q : ℝ)*√2 := by positivity
  have a : turn (count q) ≤ index q :=
    Nat.ceil_le.mpr ((div_le_iff₀ (by positivity : (0:ℝ) < √2)).mpr (Nat.floor_le n))
  have e : turn (count q) = index q := by
    refine a.antisymm (le_of_not_gt ?_)
    intro h
    have u : (turn (count q) : ℝ)+1 ≤ (index q : ℝ) := by exact_mod_cast h
    have v := mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ √2)
    have w := (walk_bound (count q)).1
    have b : (index q : ℝ)*√2 < (count q : ℝ) + 1 := Nat.lt_floor_add_one _
    unfold walk at w
    linarith [root.1]
  rw [walk,e,lane,Int.fract,← Int.natCast_floor_eq_floor n,Int.cast_natCast]
  rfl

theorem walk_gap {j k n : ℕ} (hj : j ≤ n) (hk : k ≤ n) (h : j ≠ k) :
    1 / (5 * ((n:ℝ)+1)) ≤ |walk j - walk k| := by
  let a : ℤ := (turn j : ℤ) - (turn k : ℤ)
  let b : ℤ := (j : ℤ) - (k : ℤ)
  have e : walk j - walk k = (a : ℝ)*√2 - (b : ℝ) := by
    unfold walk a b
    push_cast; ring
  rw [e]
  by_cases ha : a = 0
  · rw [ha,Int.cast_zero,zero_mul,zero_sub,abs_neg]
    have hb : b ≠ 0 := by unfold b; omega
    apply le_trans _ (int_gap b hb)
    rw [div_le_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · have ja := (turn_le j).trans hj
    have ka := (turn_le k).trans hk
    have hb : |a| ≤ ((n+1:ℕ) : ℤ) := by
      rw [abs_le]; unfold a; omega
    have g := gap (n := n+1) a b ha (by exact_mod_cast hb)
    simpa using g

end
end FiniteOrderTools.Assembly.Address
