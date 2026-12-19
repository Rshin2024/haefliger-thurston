import EvaluationMotion
/-!
# Comparison of two actual smooth changes of argument

Only the test function, which may be compactly supported, needs global
bounds. The change of argument can have arbitrarily large values. The
one derivative loss is independent of the order r.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Set
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Fun ι} {X Y : Map ι}
  {x : Space ι} {r m : ℕ} {H A B W : ℝ}

lemma mean_value (_hW : 0 ≤ W) (hA : 0 ≤ A) (u v : Space ι)
    (hv : ∀ i, |u i-v i| ≤ W) (h : ∀ x i, |value x (d i f)| ≤ A) :
    |value u f - value v f| ≤ Fintype.card ι * (A*W) := by
  let g := fun t : ℝ => v+t • (u-v)
  let d' := fun t : ℝ => fderiv ℝ f.val (g t) (u-v)
  have hd (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) : HasDerivAt (f.val ∘ g) (d' s) s := by
    have hg : HasDerivAt g (u-v) s := by
      simpa only [one_smul] using (((hasDerivAt_id' s).smul_const (u-v)).const_add v)
    exact (diff f _).hasFDerivAt.comp_hasDerivAt _ hg
  have hb (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) : |d' s| ≤ Fintype.card ι * (A*W) := by
    have hh (i : ι) :
        |fderiv ℝ f.val (g s) ((u-v) i • unit i)| ≤ A*W := by
      rw [map_smul, smul_eq_mul, abs_mul, mul_comm]
      exact mul_le_mul (h (g s) i) (hv i) (abs_nonneg _) hA
    unfold d'
    rw [←basis_repr (u-v), map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hh i)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e := unit_mvt hd hb (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  rw [Function.comp_apply, Function.comp_apply, show g 1 = u from by simp [g],
      show g 0 = v from by simp [g]] at e
  exact e

lemma At.reprice (hH : 1 ≤ H) (h : At H r m A f x) :
    At H r (m-1+1) (A * H^(1-m)) f x := by
  intro l hl
  rw [mul_assoc, ←pow_add]
  exact (h l hl).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega)) h.nn)

namespace Map

def deltaCost (ι : Type) [Fintype ι] (B : ℝ) : ℕ → ℝ
  | 0 => Fintype.card ι
  | r+1 => Fintype.card ι + Fintype.card ι * 2^r * (deltaCost ι B r * B + cost ι B r)

omit [DecidableEq ι] in
lemma deltaCost_ge (ι : Type) [Fintype ι] (hB : 0 ≤ B) (r : ℕ) :
    (Fintype.card ι : ℝ) ≤ deltaCost ι B r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have h₁ := zero_le_one.trans (cost_one ι hB r)
    have h₂ := (Nat.cast_nonneg _).trans ih
    rw [deltaCost]
    exact le_add_of_nonneg_right (by positivity)

lemma chain_delta (X Y : Map ι) (f : Fun ι) (i : ι) :
    d i (X.pull f - Y.pull f) =
      ∑ j, ((X.pull (d j f) - Y.pull (d j f)) * d i (X.coord j) +
        Y.pull (d j f) * d i (X.coord j - Y.coord j)) := by
  rw [map_sub, chain, chain, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sub];ring

lemma zero_delta (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (h : All H (r+1) (m+1) A f)
    (k : ∀ j, At H r m W (X.coord j - Y.coord j) x) :
    |jet (X.pull f - Y.pull f) x []| ≤ W * A * deltaCost ι B r := by
  rw [jet_sub, jet_nil, jet_nil]
  have hv (j : ι) : |X.fn x j - Y.fn x j| ≤ W := by
    have e := (k j).base
    rw [map_sub] at e
    exact e
  apply (mean_value hW hA (X.fn x) (Y.fn x) hv (fun y i => ((h y).deriv i).base)).trans
  rw [mul_comm _ (A*W), mul_comm A W]
  exact mul_le_mul_of_nonneg_left (deltaCost_ge ι hB r) (mul_nonneg hW hA)

set_option maxHeartbeats 800000 in
theorem delta (hH : 1 ≤ H) (hB : 0 ≤ B) (hW : 0 ≤ W) (hA : 0 ≤ A)
    (h : All H (r+1) (m+1) A f) (hx : X.Jac H r m B x) (hy : Y.Jac H r m B x)
    (k : ∀ j, At H r m W (X.coord j - Y.coord j) x) :
    At H r m (W * A * deltaCost ι B r) (X.pull f - Y.pull f) x := by
  have h₀ := zero_le_one.trans hH
  induction r generalizing m f A with
  | zero =>
    intro l hl
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    rw [List.length_nil, Nat.zero_sub, pow_zero, mul_one]
    exact zero_delta hA hB hW h k
  | succ r ih =>
    intro l hl
    cases l with
    | nil =>
      rw [List.length_nil, Nat.zero_sub, pow_zero, mul_one]
      exact zero_delta hA hB hW h k
    | cons i l =>
      have u (j : ι) :=
        ih (m:=m-1) (f:=d j f) (A:=A * H^(1-m)) (by positivity)
          (fun y => ((h y).deriv j).reprice hH)
          (hx.weaken hH (by omega) (by omega)) (hy.weaken hH (by omega) (by omega))
          (fun a => ((k a).down (by omega)).spend hH (by omega))
      have v (j : ι) : At H r (m-1) (A * cost ι B r) (Y.pull (d j f)) x :=
        compose hH hB ((((h _).deriv j).down (by omega)).spend hH (by omega))
          (hy.weaken hH (by omega) (by omega))
      have p := At.sum (s:=Finset.univ) (fun j _ =>
        ((u j).mul ((hx.weaken hH (n:=r) (p:=m-1) (by omega) (by omega)) i j) hH).add
          ((v j).mul (deriv_shift (k j) i) hH))
      rw [jet_cons, chain_delta]
      apply (p l (by simpa using hl)).trans
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, deltaCost, List.length_cons,
        show l.length+1-m = 1-m+(l.length-(m-1)) from by omega, pow_add]
      have hn : 0 ≤ W * A * Fintype.card ι * H^(1-m) * H^(l.length-(m-1)) := by positivity
      linarith

end Map

lemma Cheap.delta (ι : Type) [Fintype ι] {b : Width.Param → ℝ} (h : Cheap b) (r : ℕ) :
    Cheap (fun p => Map.deltaCost ι (b p) r) := by
  induction r with
  | zero => exact Cheap.const (by positivity : 0 ≤ (Fintype.card ι:ℝ))
  | succ r ih =>
    exact (Cheap.const (by positivity : 0 ≤ (Fintype.card ι:ℝ))).add
      ((Cheap.const (by positivity : 0 ≤ (Fintype.card ι:ℝ) * 2^r)).mul
        ((ih.mul h).add (Cheap.comp ι h r)))

end HaefligerThurston.Evaluation
