import EvaluationJet

/-!
# Pointwise composition estimates, including the top derivative

A smooth map need not be bounded. Only its positive derivatives enter
the chain estimate. The composition cost is an explicit polynomial in
the derivative bound of the inner map.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma basis_repr (v : Space ι) : (∑ i, v i • unit i) = v := by
  ext j
  change EuclideanSpace.proj (𝕜:=ℝ) j _ = v j
  rw [map_sum]
  simp only [map_smul, unit, smul_eq_mul]
  change (∑ i, v i * (EuclideanSpace.single i (1:ℝ)) j) = _
  simp [mul_ite]

lemma vector_value (U : Field ι) (x : Space ι) (i : ι) :
    vector U x i = value x (U i) := by
  change EuclideanSpace.proj (𝕜:=ℝ) i _ = _
  rw [vector, map_sum]
  simp only [map_smul, unit, smul_eq_mul]
  change (∑ j, value x (U j) * (EuclideanSpace.single j (1:ℝ)) i) = _
  simp [mul_ite]

structure Map (ι : Type) [Fintype ι] where
  fn : Space ι → Space ι
  cd : ContDiff ℝ ∞ fn

namespace Map

variable (Y : Map ι)

def pull (f : Fun ι) : Fun ι := ⟨f.val ∘ Y.fn, (smooth f).comp Y.cd⟩

def coord (i : ι) := Y.pull ((Smooth.chart ι).coord i)

lemma value_coord (x : Space ι) (i : ι) : value x (Y.coord i) = Y.fn x i := rfl

lemma value_d (x : Space ι) (f : Fun ι) (i : ι) :
    value x (d i (Y.pull f)) = fderiv ℝ f.val (Y.fn x) (fderiv ℝ Y.fn x (unit i)) := by
  change fderiv ℝ (f.val ∘ Y.fn) x (unit i) = _
  rw [fderiv_comp _ (diff f _) (Y.cd.differentiable (by simp) x)]
  rfl

lemma value_d_coord (x : Space ι) (i j : ι) :
    value x (d i (Y.coord j)) = fderiv ℝ Y.fn x (unit i) j := by
  rw [coord, value_d]
  change fderiv ℝ (EuclideanSpace.proj (𝕜:=ℝ) j) _ _ = _
  rw [ContinuousLinearMap.fderiv]
  rfl

lemma chain (f : Fun ι) (i : ι) :
    d i (Y.pull f) = ∑ j, Y.pull (d j f) * d i (Y.coord j) := by
  apply Subtype.ext; funext x
  change value x (d i (Y.pull f)) = value x (∑ j, Y.pull (d j f) * d i (Y.coord j))
  rw [value_d, ←basis_repr (fderiv ℝ Y.fn x (unit i)), map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, map_mul, value_d_coord, mul_comm]
  rfl

def Jac (H : ℝ) (r m : ℕ) (B : ℝ) (x : Space ι) :=
  ∀ i j, At H r m B (d i (Y.coord j)) x

variable {Y} {H A B : ℝ} {x : Space ι} {r m : ℕ} {f : Fun ι}

lemma Jac.weaken (h : Y.Jac H r m B x) (hH : 1 ≤ H) {n p : ℕ}
    (hr : n ≤ r) (hm : p ≤ m) : Y.Jac H n p B x :=
  fun i j => ((h i j).down hr).spend hH hm

def cost (ι : Type) [Fintype ι] (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + Fintype.card ι * 2^n * B * cost ι B n

omit [DecidableEq ι] in
lemma cost_one (ι : Type) [Fintype ι] (hB : 0 ≤ B) (r : ℕ) : 1 ≤ cost ι B r := by
  induction r with
  | zero => exact le_rfl
  | succ n ih =>
    rw [cost]
    have h0 := zero_le_one.trans ih
    exact le_add_of_nonneg_right (by positivity)

lemma deriv_shift (h : At H (r+1) m A f x) (i : ι) :
    At H r (m-1) (A*H^(1-m)) (d i f) x := by
  intro l hl
  rw [←jet_cons, mul_assoc, ←pow_add,
    show 1-m+(l.length-(m-1)) = (i::l).length-m from by simp; omega]
  exact h _ (by simpa using hl)

lemma compose (hH : 1 ≤ H) (hB : 0 ≤ B) (h : At H r m A f (Y.fn x))
    (k : Y.Jac H (r-1) (m-1) B x) : At H r m (A * cost ι B r) (Y.pull f) x := by
  have h₀ : 0 ≤ H := zero_le_one.trans hH
  induction r generalizing m A f with
  | zero =>
    intro l hl
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simpa [cost, jet_nil, show value x (Y.pull f) = value (Y.fn x) f from rfl] using h.base
  | succ r ih =>
    have ha := h.nn
    intro l hl
    cases l with
    | nil =>
      simp only [jet_nil, List.length_nil, Nat.zero_sub, pow_zero, mul_one]
      exact h.base.trans (le_mul_of_one_le_right ha (cost_one ι hB _))
    | cons i l =>
      have he (j : ι) : At H r (m-1) (2^r * ((A*H^(1-m)*cost ι B r)*B))
          (Y.pull (d j f) * d i (Y.coord j)) x :=
        (ih (deriv_shift h j) (k.weaken hH (by omega) (by omega))).mul (k i j) hH
      have hh := At.sum (s:=Finset.univ) (fun j _ => he j)
      rw [jet_cons, chain]
      apply (hh l (by simpa using hl)).trans
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cost, List.length_cons,
        show l.length+1-m = 1-m + (l.length-(m-1)) by omega, pow_add]
      have hn : 0 ≤ A * H^(1-m) * H^(l.length-(m-1)) := by positivity
      linarith

end Map
end HaefligerThurston.Evaluation
