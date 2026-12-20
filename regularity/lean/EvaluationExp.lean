import EvaluationFlowBound
/-!
# High derivatives and a uniform Taylor remainder for an actual flow

Every constant is an explicit finite polynomial in the field bounds, with
coefficients depending only on the dimension and derivative orders. The
smallness assumption is independent of the Taylor and spatial orders.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Set
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Field ι}
  {f : Fun ι} {r m n : ℕ} {z s H A U B : ℝ}

def opCost (ι : Type) [Fintype ι] (A B : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => B
  | r, n+1 => Fintype.card ι * (2^r * (A * opCost ι A B (r+1) n))

lemma op_bound (hH : 1 ≤ H) (hX : ∀ i, All H (r+n) (m+n) A (X i))
    (hf : All H (r+n) (m+n) B f) :
    All H r m (opCost ι A B r n) (op (Smooth.chart ι) X n f) := by
  induction n generalizing r m with
  | zero => exact hf
  | succ n ih =>
    have ho : All H (r+1) (m+1) (opCost ι A B (r+1) n) (op (Smooth.chart ι) X n f) :=
      ih (by rw [show r+1+n = r+(n+1) by omega, show m+1+n = m+(n+1) by omega]; exact hX)
        (by rw [show r+1+n = r+(n+1) by omega, show m+1+n = m+(n+1) by omega]; exact hf)
    intro x
    have h (i : ι) : At H r m A (X i) x :=
      ((hX i x).down (by omega)).spend hH (by omega)
    have u := At.sum (s:=Finset.univ) (fun i _ => (h i).mul ((ho x).deriv i) hH)
    rw [op_succ, act, opCost]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at u
    exact u

lemma at_one (hf : At 1 r m B f (x:=x)) (k : ℕ) : At 1 r k B f x := by
  intro l hl
  simpa only [one_pow] using hf l hl

/-- No high derivative occurs in the admissible time bound. -/
structure Small (z : ℝ) (X : Field ι) : Prop where
  unit : |z| ≤ 1
  first : ∃ U : ℝ, |z| * Fintype.card ι * U ≤ 1/2 ∧
    ∀ i j x, |value x (d i (X j))| ≤ U

def flowCost (ι : Type) [Fintype ι] (r : ℕ) (A B : ℝ) :=
  B * Map.cost ι (height ι A r) r

namespace Flow
variable (Φ : Flow z X)

lemma pull_tame {q : ℕ} (hz : Small z X) (hH : 1 ≤ H) (hA : 0 ≤ A)
    (hX : ∀ j, All H r (q+1) A (X j)) (hf : All H r m B f)
    (hm : m ≤ q+1) (hs : s ∈ Icc (0:ℝ) 1) :
    All H r m (flowCost ι r A B) (Φ.pull f s) := by
  obtain ⟨U,hu,hd⟩ := hz.first
  intro x
  have hb := Φ.jac_below hH hz.unit hA hu hd hX x s hs
  have hn := height_nn ι hA r
  cases r with
  | zero =>
    intro l hl
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simpa [flowCost, Map.cost, show value x (Φ.pull f s) = value (Φ.map s x) f from rfl]
      using (hf (Φ.map s x)).base
  | succ r =>
    exact Map.compose (Y:=Φ.stage s) hH hn (hf _) (hb.jac.weaken hH (by omega) (by omega))

def shift (s : ℝ) (i : ι) := (Φ.stage s).coord i - (Smooth.chart ι).coord i

/-- High displacement bound. Each derivative of order k ≥ 1 costs
H^max(k-(m+1),0), with a single external factor |z| at every order. -/
theorem tame (hz : Small z X) (hH : 1 ≤ H) (hA : 0 ≤ A)
    (hX : ∀ j, All H r (m+1) A (X j)) (hs : s ∈ Icc (0:ℝ) 1) (i : ι) :
    All H r (m+1) (|z| * flowCost ι r A A) (Φ.shift s i) := by
  intro x l hl
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |-z * jet ((Φ.stage t).pull (X i)) x l| ≤ |z| * flowCost ι r A A * H^(l.length-(m+1)) := by
    rw [abs_mul, abs_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Φ.pull_tame hz hH hA hX (hX i) le_rfl ht x l hl)
      (abs_nonneg _)
  have e := unit_mvt (fun t _ => Φ.coord_velocity l x i t) h hs
  rw [Φ.coord_start] at e
  rw [shift, jet_sub]
  exact e

/-- Uniform C^r remainder, from ordinary bounds on X and f through r+n.
The constants are polynomial in the two input bounds. -/
theorem remainder (hz : Small z X) (hA : 0 ≤ A)
    (hX : ∀ j, All 1 (r+n) 0 A (X j)) (hf : All 1 (r+n) 0 B f) :
    All 1 r 0 (|z|^n * flowCost ι r A (opCost ι A B r n))
      (Φ.pull f 1 - taylor (Smooth.chart ι) (K ι z) n X f) := by
  have hu (j : ι) (x : Space ι) := at_one ((hX j x).down (show r ≤ r+n by omega)) 1
  have ho := op_bound (m:=0) (r:=r) (n:=n) le_rfl
    (fun j x => at_one (hX j x) _) (fun x => at_one (hf x) _)
  intro x l hl
  rw [one_pow, mul_one]
  apply Φ.taylor_bound
  intro t ht
  simpa only [one_pow, mul_one, jet, L] using Φ.pull_tame hz le_rfl hA hu ho (by omega) ht x l hl

/-- Coordinates need one fewer spatial derivative of the generator
than an arbitrary test function. No bound on the coordinate itself is used. -/
theorem coordinate_remainder (hz : Small z X) (hA : 0 ≤ A)
    (hX : ∀ j, All 1 (r+(n+1)) 0 A (X j)) (i : ι) :
    All 1 r 0 (|z|^(n+2) * flowCost ι r A (opCost ι A A r (n+1)))
      (Φ.shift 1 i - K ι z * disp (Smooth.chart ι) (K ι z) n X i) := by
  have hu (j : ι) (x : Space ι) := at_one ((hX j x).down (show r ≤ r+(n+1) by omega)) 1
  have ho := op_bound (m:=0) (r:=r) (n:=n+1) le_rfl
    (fun j x => at_one (hX j x) _) (fun x => at_one (hX i x) _)
  intro x l hl
  rw [one_pow, mul_one, shift, sub_sub]
  apply Φ.coordinate_bound
  intro t ht
  simpa only [one_pow, mul_one, jet, L] using Φ.pull_tame hz le_rfl hA hu ho (by omega) ht x l hl

end Flow
end HaefligerThurston.Evaluation
