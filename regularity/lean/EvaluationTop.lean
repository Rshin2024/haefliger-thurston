import EvaluationChain
/-!
# Highest derivative in the composition with a flow

Only the first derivative of f multiplies the top derivative of the inner
map. All other constants, even if large, occur in the lower-order term.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Map
variable {Y : Map ι} {H A B M U : ℝ} {x : Space ι} {r m : ℕ} {f : Fun ι}

def Below (Y : Map ι) (H : ℝ) (r m : ℕ) (B : ℝ) (x : Space ι) :=
  ∀ i j (l : List ι), l.length < r → |jet (d i (Y.coord j)) x l| ≤ B * H^(l.length-m)

lemma Below.jac (h : Y.Below H (r+1) m B x) : Y.Jac H r m B x :=
  fun i j l hl => h i j l (by omega)

lemma pull_bound (hH : 1 ≤ H) (hB : 0 ≤ B) (h : At H r m A f (Y.fn x))
    (k : Y.Below H r m B x) : At H r m (A * cost ι B r) (Y.pull f) x := by
  cases r with
  | zero =>
    intro l hl
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simpa [cost, show value x (Y.pull f) = value (Y.fn x) f from rfl] using h.base
  | succ r => exact compose hH hB h (k.jac.weaken hH le_rfl (by omega))

def tailCost (ι : Type) [Fintype ι] (r : ℕ) (A B : ℝ) :=
  Fintype.card ι * 2^r * A * cost ι B r * B

omit [DecidableEq ι] in
lemma tailCost_nn (ι : Type) [Fintype ι] (r : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ tailCost ι r A B := by
  have hh := zero_le_one.trans (cost_one ι hB r)
  unfold tailCost
  positivity

lemma top_bound (hH : 1 ≤ H) (hB : 0 ≤ B) (i : ι) (l : List ι)
    (h : At H (l.length+1) (m+1) A f (Y.fn x)) (hd : ∀ j, |value (Y.fn x) (d j f)| ≤ U)
    (k : Y.Below H l.length m B x) (q : ∀ j, |jet (Y.coord j) x (i::l)| ≤ M) :
    |jet (Y.pull f) x (i::l)| ≤
      Fintype.card ι * U * M + tailCost ι l.length A B * H^(l.length-m) := by
  have hA := h.nn
  have h₀ := zero_le_one.trans hH
  let T := A * cost ι B l.length * B * H^(l.length-m)
  have hh := zero_le_one.trans (cost_one ι hB l.length)
  have ht : 0 ≤ T := by unfold T; positivity
  have bound (j : ι) :
      |jet (Y.pull (d j f) * d i (Y.coord j)) x l| ≤ U*M + 2^l.length*T := by
    have hj := pull_bound hH hB (h.deriv j) k
    have e : |jet (Y.pull (d j f) * d i (Y.coord j)) x l -
        value x (Y.pull (d j f)) * jet (d i (Y.coord j)) x l| ≤ 2^l.length*T := by
      apply jet_mul_tail ht
      intro a b hab ha
      rw [abs_mul]
      apply (mul_le_mul (hj a (by omega)) (k i j b (by omega)) (abs_nonneg _)
        (by positivity)).trans
      rw [mul_mul_mul_comm, ←pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega)) (by positivity)
    have u : |value x (Y.pull (d j f))| ≤ U := hd j
    have v : |jet (d i (Y.coord j)) x l| ≤ M := by rw [←jet_cons];exact q j
    have e' : |value x (Y.pull (d j f)) * jet (d i (Y.coord j)) x l| ≤ U*M := by
      rw [abs_mul]
      exact mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)
    have r := (abs_sub_abs_le_abs_sub _ _).trans e
    linarith
  rw [jet_cons, chain, jet_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => bound j)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold tailCost T
  exact le_of_eq (by ring)

end Map
end HaefligerThurston.Evaluation
