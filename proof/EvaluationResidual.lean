import EvaluationEstimate
import EvaluationDiffeo
/-!
# Local weighted pullback remainders for arbitrary smooth scalar tests
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Set Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Field ι} {f : Fun ι}
  {r m n : ℕ} {z t H A B : ℝ}

lemma op_at {x : Space ι} (hH : 1 ≤ H) (hX : ∀ i, At H (r+n) (m+n) A (X i) x)
    (hf : At H (r+n) (m+n) B f x) :
    At H r m (opCost ι A B r n) (op (Smooth.chart ι) X n f) x := by
  induction n generalizing r m with
  | zero => exact hf
  | succ n ih =>
    have ho : At H (r+1) (m+1) (opCost ι A B (r+1) n) (op (Smooth.chart ι) X n f) x :=
      ih (by rw [show r+1+n = r+(n+1) by omega, show m+1+n = m+(n+1) by omega]; exact hX)
        (by rw [show r+1+n = r+(n+1) by omega, show m+1+n = m+(n+1) by omega]; exact hf)
    have h (i : ι) : At H r m A (X i) x :=
      ((hX i).down (by omega)).spend hH (by omega)
    have u := At.sum (s:=Finset.univ) (fun i _ => (h i).mul (ho.deriv i) hH)
    rw [op_succ, act, opCost]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at u
    exact u

lemma Small.restrict (ht : Small t X) (he : |z| ≤ |t|) : Small z X := by
  obtain ⟨U,hU,hd⟩ := ht.first
  by_cases hu : 0 ≤ U
  · exact ⟨he.trans ht.unit, U,
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) hu).trans hU,hd⟩
  · exact ⟨he.trans ht.unit,0,by simp, fun i j x => (hd i j x).trans (le_of_not_ge hu)⟩

namespace Flow
variable (Φ : Flow z X)

lemma stays (hX : X ∈ onBall ι 2) (s : ℝ) {x : Space ι} (hx : x ∈ box ι) :
    Φ.map s x ∈ box ι := by
  by_contra hn
  have e := Φ.fixed hX s (lt_of_not_ge (mt mem_closedBall.mpr hn))
  have k : Φ.map s x = x := (Φ.diffeo hX s).injective e
  exact hn (k.symm ▸ hx)

theorem local_remainder (hz : Small z X) (hp : X ∈ onBall ι 2) (hH : 1 ≤ H)
    (hA : 0 ≤ A) (hX : ∀ i, All H (r+n) (m+n+1) A (X i))
    (hf : On H (r+n) (m+n) B f) :
    On H r m (|z|^n * flowCost ι r A (opCost ι A B r n))
      (Φ.pull f 1 - taylor (Smooth.chart ι) (K ι z) n X f) := by
  obtain ⟨U,hu,hd⟩ := hz.first
  have hu' (j : ι) (x : Space ι) : At H r (m+1) A (X j) x :=
    ((hX j x).down (by omega)).spend hH (by omega)
  intro x hx l hl
  rw [mul_assoc]
  apply Φ.taylor_bound
  intro s hs
  have q := op_at (r:=r) (m:=m) (n:=n) hH
    (fun i => (hX i _).spend hH (by omega)) (hf _ (Φ.stays hp s hx))
  have k := Φ.jac_below hH hz.unit hA hu hd hu' x s hs
  have hn := height_nn ι hA r
  cases r with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    rw [List.length_nil, Nat.zero_sub, pow_zero, mul_one, flowCost, Map.cost, mul_one]
    exact q.base
  | succ r =>
    exact Map.compose (Y:=Φ.stage s) hH hn q
      (k.jac.weaken hH le_rfl (by omega)) l hl

end Flow
end HaefligerThurston.Evaluation
