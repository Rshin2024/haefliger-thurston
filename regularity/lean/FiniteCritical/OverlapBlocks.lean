import FiniteCritical.OverlapGrid
import Mathlib.Tactic.FieldSimp

/-! # Derivatives of a Whitney fragment
This proves (16) and its uniform little-o improvement directly from (10)
and (12), retaining the powers of the side length needed at the boundary.
-/

noncomputable section
namespace Critical.Overlap
open Set Metric FiniteOrderTools.Rapid

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I : Type*} {r M : ℕ} {K A : ℝ}
variable {E O : Set X} {h : X → X}

def blockCost (r : ℕ) (K : ℝ) := 2^r * K * K^r

def jetCost (r : ℕ) (K : ℝ) := blockCost r K * K^r

lemma blockCost_pos (r : ℕ) (hk : 0 < K) : 0 < blockCost r K := by
  unfold blockCost
  positivity

lemma jetCost_pos (r : ℕ) (hk : 0 < K) : 0 < jetCost r K := by
  unfold jetCost blockCost
  positivity

private lemma product_power {d l : ℝ} {i j : ℕ}
    (ha : 0 ≤ A) (hd : 0 ≤ d) (hk : 1 ≤ K) (hl : 0 < l)
    (h : d ≤ K*l) (hi : i ≤ j) (hj : j ≤ r) :
    K / l^i * (A * d^(r-(j-i))) ≤ K * K^r * A * l^(r-j) := by
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hl' := pow_pos hl i
  calc
    _ ≤ K / l^i * (A * (K*l)^(r-(j-i))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hd h _) ha) (by positivity)
    _ = K * K^(r-(j-i)) * A * l^(r-j) := by
      rw [mul_pow, show r-(j-i)=r-j+i by omega, pow_add l]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (Nat.sub_le ..)) hk'.le) ha)
        (pow_nonneg hl.le _)

namespace Grid
variable (P : Grid I O r M K)

def block (q : I) (h : X → X) (x : X) := P.ρ q x • h x

lemma block_regular (q : I) (hh : ContDiff ℝ r h) : ContDiff ℝ r (P.block q h) :=
  (P.regular q).smul hh

lemma block_zero (q : I) (h : X → X) (x : X) (j : ℕ) (hx : q ∉ P.active x) :
    iteratedFDeriv ℝ j (P.block q h) x = 0 := by
  by_contra hn
  exact hx ((P.membership x q).mpr (P.support q
    (tsupport_smul_subset_left (P.ρ q) h (support_iteratedFDeriv_subset j hn))))

/-- Pointwise form of (16), so the coefficient A may also be taken from
the little-o version of (12) on a small-scale tail. -/
lemma block_bound (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : ContDiff ℝ r h)
    (ha : 0 ≤ A) (x : X) (q : I) (hj : ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j h x‖ ≤ A * depth E x ^ (r-j)) (j : ℕ) (hjr : j ≤ r) :
    ‖iteratedFDeriv ℝ j (P.block q h) x‖ ≤ blockCost r K * A * P.side q ^ (r-j) := by
  have hl := P.positive q
  have hk := zero_lt_one.trans_le P.constant
  by_cases hq : q ∈ P.active x
  · have hd : depth E x ≤ K * P.side q :=
      (depth_mono he ho x).trans (P.depth_le q x ((P.membership x q).mp hq))
    refine (norm_iteratedFDeriv_smul_le (P.regular q) hh x
      (n:=j) (by exact_mod_cast hjr)).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
            (K * K^r * A * P.side q ^ (r-j)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hle : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans _ (product_power ha (depth_nonneg ..) P.constant hl hd hle hjr)
        exact mul_le_mul (P.scaled _ _ _ (hle.trans hjr)) (hj _ ((Nat.sub_le j i).trans hjr))
          (norm_nonneg _) (by positivity)
      _ = 2^j * (K * K^r * A * P.side q ^ (r-j)) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ 2^r * (K * K^r * A * P.side q ^ (r-j)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjr) (by positivity)
      _ = _ := by unfold blockCost; ring
  rw [P.block_zero _ _ _ _ hq, norm_zero]
  exact mul_nonneg (mul_nonneg (blockCost_pos r hk).le ha) (pow_nonneg hl.le _)

lemma block_jet (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : ContDiff ℝ r h)
    (ha : 0 ≤ A) (x : X) (q : I) (hj : ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j h x‖ ≤ A * depth E x ^ (r-j)) :
    At (P.block q h) r x (jetCost r K * A) := by
  have hk := zero_lt_one.trans_le P.constant
  intro j hjr
  refine (P.block_bound he ho hh ha x q hj j hjr).trans ?_
  have hp := (pow_le_pow_left₀ (P.positive q).le (P.bounded q) (r-j)).trans
    (pow_le_pow_right₀ P.constant (Nat.sub_le ..))
  apply (mul_le_mul_of_nonneg_left hp (mul_nonneg (blockCost_pos r hk).le ha)).trans
  exact le_of_eq (by unfold jetCost; ring)

lemma block_size (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : Flat E h r A) (q : I) :
    Size (P.block q h) r (jetCost r K * A) :=
  fun x => P.block_jet he ho hh.regular hh.nonneg x q (hh.jet x)

/-- The coefficient tends uniformly to zero outside a finite set of cubes. -/
theorem block_tail (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : Flat E h r A)
    {η : ℝ} (hη : 0 < η) :
    ∃ s : Finset I, ∀ q ∉ s, Size (P.block q h) r η := by
  have hk := zero_lt_one.trans_le P.constant
  have hc := jetCost_pos r hk
  obtain ⟨δ,hδ,ht⟩ := hh.little (η / jetCost r K) (div_pos hη hc)
  let S := P.largeFinite (δ / K) (div_pos hδ hk)
  refine ⟨S.toFinset, fun q hq x => ?_⟩
  by_cases hx : q ∈ P.active x
  · have hl : P.side q < δ/K := lt_of_not_ge (fun e => hq (S.mem_toFinset.mpr e))
    have hd : depth E x < δ := by
      refine (depth_mono he ho x).trans_lt ((P.depth_le q x
        ((P.membership x q).mp hx)).trans_lt ?_)
      rw [mul_comm]
      exact (lt_div_iff₀ hk).mp hl
    have hsmall := P.block_jet he ho hh.regular (div_nonneg hη.le hc.le) x q (ht x hd)
    rwa [mul_div_cancel₀ _ hc.ne'] at hsmall
  intro j _
  rw [P.block_zero _ _ _ _ hx, norm_zero]
  exact hη.le

end Grid
end Critical.Overlap

