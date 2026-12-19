import EvaluationFlow
/-!
# Weighted pointwise estimates for mixed partial derivatives

A weight H ≥ 1 measures the price of one derivative above the m
prepaid ones. Leibniz's rule is used in a form isolating the unique
top derivative of a designated factor, without a combinatorial multiplier.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev d (i : ι) := (Smooth.chart ι).d i
abbrev L (l : List ι) := wordMap (Smooth.chart ι) l
def jet (f : Fun ι) (x : Space ι) (l : List ι) := value x (L l f)

variable {f g : Fun ι} {x : Space ι} {l : List ι} {M : ℝ}

@[simp] lemma jet_nil (f : Fun ι) (x : Space ι) : jet f x [] = value x f := rfl

lemma jet_cons (f : Fun ι) (x : Space ι) (i : ι) (l : List ι) :
    jet f x (i::l) = jet (d i f) x l := by
  exact congrArg (value x) (partials_comm (Smooth.chart ι) i l f).symm

lemma jet_add (f g : Fun ι) (x : Space ι) (l : List ι) :
    jet (f+g) x l = jet f x l + jet g x l := by simp [jet]

lemma jet_sub (f g : Fun ι) (x : Space ι) (l : List ι) :
    jet (f-g) x l = jet f x l - jet g x l := by simp [jet]

lemma jet_sum {J : Type} (s : Finset J) (F : J → Fun ι) (x : Space ι) (l : List ι) :
    jet (∑ i ∈ s, F i) x l = ∑ i ∈ s, jet (F i) x l := by simp [jet]

lemma jet_mul_cons (f g : Fun ι) (x : Space ι) (i : ι) (l : List ι) :
    jet (f*g) x (i::l) = jet (f * d i g) x l + jet (d i f * g) x l := by
  rw [jet_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, jet_add]

lemma jet_mul_bound (h : ∀ a b : List ι, a.length+b.length=l.length →
    |jet f x a * jet g x b| ≤ M) :
    |jet (f*g) x l| ≤ 2^l.length*M := by
  induction l generalizing f g with
  | nil =>
    have he := h [] [] rfl
    simpa using he
  | cons i l ih =>
    have e : |jet (f * d i g) x l| ≤ 2^l.length*M := by
      apply ih
      intro a b hb
      rw [← jet_cons]
      exact h a (i::b) (by simp; omega)
    have p : |jet (d i f * g) x l| ≤ 2^l.length*M := by
      apply ih
      intro a b hb
      rw [← jet_cons]
      exact h (i::a) b (by simp; omega)
    rw [jet_mul_cons, List.length_cons, pow_succ]
    apply (abs_add_le _ _).trans
    linarith

/-- Only derivatives of the second factor of order strictly below the
target order are used on the right. -/
lemma jet_mul_tail (hM : 0 ≤ M) (h : ∀ a b : List ι, a.length+b.length=l.length →
    0 < a.length → |jet f x a * jet g x b| ≤ M) :
    |jet (f*g) x l - value x f * jet g x l| ≤ 2^l.length*M := by
  induction l generalizing f g with
  | nil =>
    change |value x (f*g) - value x f * value x g| ≤ _
    simpa using hM
  | cons i l ih =>
    have e : |jet (f * d i g) x l - value x f * jet (d i g) x l| ≤ 2^l.length*M := by
      apply ih
      intro a b hb ha
      rw [← jet_cons]
      exact h a (i::b) (by simp; omega) ha
    have p : |jet (d i f * g) x l| ≤ 2^l.length*M := by
      apply jet_mul_bound
      intro a b hb
      rw [← jet_cons]
      exact h (i::a) b (by simp; omega) (by simp)
    rw [jet_mul_cons, jet_cons, List.length_cons, pow_succ, add_sub_right_comm]
    apply (abs_add_le _ _).trans
    linarith

/-- Derivative control through order r with m derivatives paid in advance. -/
def At (H : ℝ) (r m : ℕ) (B : ℝ) (f : Fun ι) (x : Space ι) :=
  ∀ l : List ι, l.length ≤ r → |jet f x l| ≤ B * H^(l.length-m)

def All (H : ℝ) (r m : ℕ) (B : ℝ) (f : Fun ι) := ∀ x, At H r m B f x

variable {H A B : ℝ} {r m n : ℕ}

lemma At.base (h : At H r m B f x) : |value x f| ≤ B := by simpa using h [] (by simp)
lemma At.nn (h : At H r m B f x) : 0 ≤ B := (abs_nonneg _).trans h.base
lemma At.down (h : At H r m B f x) (e : n ≤ r) : At H n m B f x :=
  fun l hl => h l (hl.trans e)

lemma At.enlarge (h : At H r m B f x) (hH : 0 ≤ H) (e : B ≤ A) : At H r m A f x :=
  fun l hl => (h l hl).trans (mul_le_mul_of_nonneg_right e (pow_nonneg hH _))

lemma At.spend (h : At H r m B f x) (hH : 1 ≤ H) (e : n ≤ m) : At H r n B f x :=
  fun l hl => (h l hl).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hH (Nat.sub_le_sub_left e _)) h.nn)

lemma At.deriv (h : At H (r+1) (m+1) B f x) (i : ι) : At H r m B (d i f) x := by
  intro l hl
  simpa only [jet_cons, List.length_cons, Nat.succ_sub_succ_eq_sub] using
    h (i::l) (by simpa using hl)

lemma At.deriv_high (h : At H (r+1) 0 B f x) (i : ι) : At H r 0 (B*H) (d i f) x := by
  intro l hl
  simpa only [jet_cons, List.length_cons, Nat.sub_zero, pow_succ', mul_assoc] using
    h (i::l) (by simpa using hl)

lemma At.add (h : At H r m A f x) (k : At H r m B g x) : At H r m (A+B) (f+g) x := by
  intro l hl
  rw [jet_add, add_mul]
  exact (abs_add_le ..).trans (add_le_add (h _ hl) (k _ hl))

lemma At.sub (h : At H r m A f x) (k : At H r m B g x) : At H r m (A+B) (f-g) x := by
  intro l hl
  rw [jet_sub, add_mul]
  exact (abs_sub ..).trans (add_le_add (h _ hl) (k _ hl))

lemma At.mul (h : At H r m A f x) (k : At H r m B g x) (hH : 1 ≤ H) :
    At H r m (2^r * (A*B)) (f*g) x := by
  intro l hl
  have h₀ : 0 ≤ H := zero_le_one.trans hH
  have e := h.nn
  have q := k.nn
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl)
    (show 0 ≤ A*B * H^(l.length-m) by positivity))
  apply jet_mul_bound
  intro a b hab
  rw [abs_mul]
  apply (mul_le_mul (h a (by omega)) (k b (by omega)) (abs_nonneg _)
    (mul_nonneg e (pow_nonneg h₀ _))).trans
  rw [mul_mul_mul_comm, ←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega)) (mul_nonneg e q)

lemma At.sum {J : Type} {s : Finset J} {F : J → Fun ι} {B : J → ℝ}
    (h : ∀ i ∈ s, At H r m (B i) (F i) x) :
    At H r m (∑ i ∈ s, B i) (∑ i ∈ s, F i) x := by
  intro l hl
  rw [jet_sum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => h i hi l hl)

end HaefligerThurston.Evaluation
