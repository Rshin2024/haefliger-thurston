import FiniteCritical.PackInverse
import FiniteCritical.Control

/-!
# Finite inverse products and their differences

New inverse letters are composed on the left. The difference of two
successive products then contains the *new* displacement evaluated on the
old product. This keeps derivative estimates at fixed order r.
-/

noncomputable section
namespace Critical.Pack
open Equiv Metric Set
open FiniteOrderTools
open Critical.Calculus (cost cost_ge)

variable {r j m : ℕ} {ε R : ℝ}

/-- Conversion from the original geometric bound to the forward tail bound. -/
def factor (r : ℕ) := 16 * (cost r)^2

/-- A threshold independent of the support and of the actual sequence. -/
def threshold (r : ℕ) := 1 / (2 * factor r)

theorem factor_pos (r : ℕ) : 0 < factor r := by
  unfold factor
  have h : 0 < cost r := zero_lt_one.trans_le (cost_ge _)
  positivity

theorem threshold_pos (r : ℕ) : 0 < threshold r := by
  have h := factor_pos r
  unfold threshold
  positivity

namespace Column

def decay (j : ℕ) : ℝ := (1/2:ℝ)^j

theorem decay_pos (j : ℕ) : 0 < decay j := by unfold decay; positivity

theorem decay_le (j : ℕ) : decay j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem decay_add (j m : ℕ) : decay (j+m) = decay j * decay m := pow_add _ _ _

theorem decay_succ (j : ℕ) : decay (j+1) = decay j * (1/2:ℝ) := pow_succ _ _

/-- A single inverse letter starting at j. -/
def letter (r : ℕ) (ε : ℝ) (j : ℕ) := 2 * cost r * (ε * decay j)

/-- Budget for the product of the first m inverse letters starting at j. -/
def budget (r : ℕ) (ε : ℝ) (j m : ℕ) := 4 * letter r ε j * (1 - decay m)

theorem letter_nonneg (r : ℕ) (he : 0 ≤ ε) (j : ℕ) : 0 ≤ letter r ε j := by
  have h := Calculus.cost_nonneg r
  have t := decay_pos j
  unfold letter
  positivity

theorem budget_nonneg (r : ℕ) (he : 0 ≤ ε) (j m : ℕ) : 0 ≤ budget r ε j m :=
  mul_nonneg (mul_nonneg (by norm_num) (letter_nonneg r he _)) (sub_nonneg.mpr (decay_le _))

theorem budget_le (r : ℕ) (he : 0 ≤ ε) (j m : ℕ) :
    budget r ε j m ≤ 4 * letter r ε j :=
  mul_le_of_le_one_right (mul_nonneg (by norm_num) (letter_nonneg r he _))
    (sub_le_self _ (decay_pos _).le)

theorem budget_succ (r : ℕ) (ε : ℝ) (j m : ℕ) :
    budget r ε j (m+1) = budget r ε j m + 2 * letter r ε j * decay m := by
  unfold budget
  rw [decay_succ]
  ring

theorem letter_add (r : ℕ) (ε : ℝ) (j m : ℕ) :
    letter r ε (j+m) = letter r ε j * decay m := by
  unfold letter
  rw [decay_add]
  ring

theorem converted (r : ℕ) (ε : ℝ) (j : ℕ) :
    2 * cost r * (4 * letter r ε j) = factor r * ε * decay j := by
  unfold letter factor
  ring

theorem small_total (he : 0 ≤ ε) (hs : ε ≤ threshold r) (j : ℕ) :
    2 * cost r * (4 * letter r ε j) ≤ 1 := by
  have hf := factor_pos r
  have ht := (le_div_iff₀ (by positivity : 0 < 2 * factor r)).mp hs
  rw [converted]
  exact (mul_le_of_le_one_right (by positivity) (decay_le j)).trans (by linarith)

theorem total_lt (he : 0 ≤ ε) (hs : ε ≤ threshold r) (j : ℕ) :
    4 * letter r ε j < 1 := by
  have h := mul_le_mul_of_nonneg_right (cost_ge r) (letter_nonneg r he j)
  linarith [small_total he hs j]

theorem letter_le (he : 0 ≤ ε) (hs : ε ≤ threshold r) (j : ℕ) :
    letter r ε j ≤ 1 := by
  linarith [total_lt he hs j, letter_nonneg r he j]

theorem budget_unit (he : 0 ≤ ε) (hs : ε ≤ threshold r) (j m : ℕ) :
    budget r ε j m ≤ 1 :=
  (budget_le r he j m).trans (total_lt he hs j).le

theorem increment (he : 0 ≤ ε) (hs : ε ≤ threshold r) (j m : ℕ) :
    letter r ε (j+m) * (1 + cost r * budget r ε j m) ≤
      2 * letter r ε j * decay m := by
  have h := mul_le_mul_of_nonneg_left (budget_le r he j m) (Calculus.cost_nonneg r)
  have ht : 1 + cost r * budget r ε j m ≤ 2 := by linarith [small_total he hs j]
  exact (mul_le_mul_of_nonneg_left ht (letter_nonneg r he (j+m))).trans_eq
    (by rw [letter_add]; ring)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℕ → Perm E}

def rev (b : ℕ → Perm E) (j : ℕ) : ℕ → Perm E
  | 0 => 1
  | m+1 => (b (j+m))⁻¹ * rev b j m

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem rev_step (b : ℕ → Perm E) (j m : ℕ) :
    rev b j (m+1) = rev b (j+1) m * (b j)⁻¹ := by
  induction m with
  | zero => simp [rev]
  | succ m ih =>
    rw [rev, ih, rev, show j+(m+1)=j+1+m by omega, mul_assoc]

def term (b : ℕ → Perm E) (j m : ℕ) : E → E :=
  disp (b (j+m))⁻¹ ∘ (rev b j m : E → E)

omit [NormedSpace ℝ E] in
theorem term_step (b : ℕ → Perm E) (j m : ℕ) (x : E) :
    term b j (m+1) x = term b (j+1) m ((b j)⁻¹ x) := by
  unfold term
  rw [rev_step, show j+(m+1)=j+1+m by omega]
  rfl

omit [NormedSpace ℝ E] in
theorem term_diff (b : ℕ → Perm E) (j m : ℕ) (x : E) :
    term b j m x = rev b j (m+1) x - rev b j m x := rfl

theorem rev_small (he : 0 ≤ ε) (hs : ε ≤ threshold r)
    (hb : ∀ j, Small r R (ε * decay j) (b j)) (j m : ℕ) :
    Small r R (budget r ε j m) (rev b j m) := by
  induction m with
  | zero =>
    refine ⟨Shift.Supported.one _, contDiff_id, contDiff_id,?_⟩
    intro x k _
    have hz : (rev b j 0 : E → E) - id = 0 := funext fun y => sub_self y
    rw [hz, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact budget_nonneg r he j 0
  | succ m ih =>
    have h := (hb (j+m)).inv (letter_le he hs (j+m))
    exact (h.mul ih (budget_unit he hs j m)).mono le_rfl
      ((add_le_add_right (increment he hs j m) _).trans_eq (budget_succ r ε j m).symm)

theorem term_regular (he : 0 ≤ ε) (hs : ε ≤ threshold r)
    (hb : ∀ j, Small r R (ε * decay j) (b j)) (j m : ℕ) :
    ContDiff ℝ r (term b j m) :=
  ((hb (j+m)).back.sub contDiff_id).comp (rev_small he hs hb j m).regular

theorem term_size (he : 0 ≤ ε) (hs : ε ≤ threshold r)
    (hb : ∀ j, Small r R (ε * decay j) (b j)) (j m : ℕ) :
    Rapid.Size (term b j m) r (2 * letter r ε j * decay m) := by
  have h := (hb (j+m)).inv (letter_le he hs (j+m))
  have k := rev_small he hs hb j m
  intro x
  exact (Calculus.comp (h.regular.sub contDiff_id) k.regular (h.size _) (k.size x)
    (budget_unit he hs j m)).mono le_rfl (increment he hs j m)

theorem term_off (he : 0 ≤ ε) (hs : ε ≤ threshold r)
    (hb : ∀ j, Small r R (ε * decay j) (b j)) (j m : ℕ)
    (x : E) (hx : x ∉ closedBall 0 R) :
    term b j m x = 0 := by
  rw [term_diff,(rev_small he hs hb _ _).supp x hx,(rev_small he hs hb _ _).supp x hx,sub_self]

end Column
end Critical.Pack
