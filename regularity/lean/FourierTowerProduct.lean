import FourierTowerMotion
/-!
# Estimates for arbitrary-length words in periodic lifts

A bound on the *sum* of displacement gauges gives a bound on the
product gauge independent of the number and ordering of letters.
At the first derivative we keep the sharp exponential. At any fixed
higher order we partition at a fixed derivative budget.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real AffinePlot.Sheets
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι] {r : ℕ} {a b : ℝ} {g h : Lifts ι}

def cost (r : ℕ) (a b : ℝ) := (r.factorial:ℝ)*a*(b+1)^r+b

lemma gauge_mul (hg : torusGauge g r ≤ a) (hh : torusGauge h r ≤ b) :
    torusGauge (g*h) r ≤ cost r a b := by
  have ha := (Tame.gauge_nn g r).trans hg
  have hb := (Tame.gauge_nn h r).trans hh
  apply torusGauge_le
  rw [Tame.shift_mul]
  have hf := (regular g).smooth
  have hj := (regular h).smooth
  intro x
  apply Rapid.At.add (hf.comp (action_smooth h)) hj _ ((Tame.size h _ x).mono le_rfl hh)
  intro i hi
  have he (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ i) :
      ‖iteratedFDeriv ℝ j (action h) x‖ ≤ (b+1)^j := by
    have h₀ := ThinArray.action_estimate hj ((Tame.size h _ x).mono le_rfl hh) j h₁ (h₂.trans hi)
    rwa [displacement,sub_add_cancel] at h₀
  apply (norm_iteratedFDeriv_comp_le (n:=i) hf (action_smooth h)
    (by simp) x ((Tame.size g _ _).mono hi hg) he).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hi)) ha)
    (pow_le_pow_right₀ (le_add_of_nonneg_left hb) hi) (by positivity) (by positivity)

lemma gauge_one (ι : Type) [Fintype ι] (r : ℕ) : torusGauge (1:Lifts ι) r = 0 := by
  apply le_antisymm _ (Tame.gauge_nn _ _)
  apply torusGauge_le
  intro x i _
  rw [displacement,action_one,sub_self,show (0:Smooth.Space ι → Smooth.Space ι) = fun _ => 0 from rfl,
    iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]

def total (r : ℕ) (l : List (Lifts ι)) := (l.map (fun g => torusGauge g r)).sum

lemma total_nil (ι : Type) [Fintype ι] (r : ℕ) : total r ([]:List (Lifts ι)) = 0 := rfl
lemma total_cons (g : Lifts ι) (l : List (Lifts ι)) (r : ℕ) :
    total r (g::l) = torusGauge g r+total r l := rfl
lemma total_append (u v : List (Lifts ι)) (r : ℕ) :
    total r (u++v) = total r u+total r v := by simp only [total,List.map_append,List.sum_append]
lemma total_nn (r : ℕ) (l : List (Lifts ι)) : 0 ≤ total r l := by
  induction l with
  | nil => exact le_rfl
  | cons g l ih => exact add_nonneg (Tame.gauge_nn g r) ih

theorem first_product (l : List (Lifts ι)) :
    torusGauge l.prod 1 + 1 ≤ exp (total 1 l) := by
  induction l with
  | nil => rw [List.prod_nil,gauge_one,total_nil,exp_zero,zero_add]
  | cons g l ih =>
    rw [List.prod_cons,total_cons,exp_add]
    apply le_trans _ (mul_le_mul (add_one_le_exp _) ih (by have := Tame.gauge_nn l.prod 1;positivity)
      (exp_pos _).le)
    have e := gauge_mul (le_refl (torusGauge g 1)) (le_refl (torusGauge l.prod 1))
    simp only [cost,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at e
    linarith

def boxPrice (r : ℕ) : ℝ := r.factorial*2^r

lemma boxPrice_ge (r : ℕ) : 1 ≤ boxPrice r :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r)
    (one_le_pow₀ (by norm_num))

theorem block (l : List (Lifts ι)) (h : boxPrice r * total r l ≤ 1) :
    torusGauge l.prod r ≤ boxPrice r * total r l := by
  induction l with
  | nil => rw [List.prod_nil,gauge_one,total_nil,mul_zero]
  | cons g l ih =>
    rw [List.prod_cons,total_cons,mul_add]
    have ha := Tame.gauge_nn g r
    have hb := total_nn r l
    have he := zero_le_one.trans (boxPrice_ge r)
    have hl : boxPrice r * total r l ≤ 1 := by
      rw [total_cons,mul_add] at h
      exact (le_add_of_nonneg_left (mul_nonneg he ha)).trans h
    apply (gauge_mul (le_refl (torusGauge g r)) (ih hl)).trans
    unfold cost
    apply add_le_add_left
    have hq : boxPrice r*total r l + 1 ≤ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq r) (by positivity)).trans_eq
      (by unfold boxPrice;ring)

end HaefligerThurston.Fourier.Tower
