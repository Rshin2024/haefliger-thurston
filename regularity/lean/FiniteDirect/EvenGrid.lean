import FiniteDirect.EvenData
import FiniteCritical.PackShift
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A rectangular array of smooth contractions in every positive dimension

The M^n centers lie in the closed half-ball. The spacing is eight
times the chosen contraction ratio, with strict room between the
images even at the smallest values of the parameters.
-/
noncomputable section
namespace HTFamily.G.Packing
open Metric

variable {n M : ℕ}

private def coord (n : ℕ) (i : Fin M) : ℝ := ((i.val : ℝ) / M - 1/2) / n

private lemma ratio_bounds (hn : 0 < n) (hM : 0 < M) :
    0 < ratio n M ∧ ratio n M ≤ 1/8 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have h3 : 1 ≤ (n:ℝ) * M := one_le_mul_of_one_le_of_one_le h1 h2
  unfold ratio
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma coord_sq (i : Fin M) (n : ℕ) : coord n i ^ 2 ≤ (1/4) / (n:ℝ)^2 := by
  have hM : (0:ℝ) < M := by exact_mod_cast i.pos
  have hu : (i.val : ℝ) / M ≤ 1 := (div_le_one hM).mpr (by exact_mod_cast i.isLt.le)
  have hl : (0:ℝ) ≤ (i.val : ℝ) / M := by positivity
  unfold coord
  rw [div_pow]
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

private lemma coord_dist (hn : 0 < n) (hM : 0 < M) (i j : Fin M) (h : i ≠ j) :
    8 * ratio n M ≤ |coord n i - coord n j| := by
  have hp : (0:ℝ) < M := by positivity
  have hq : (0:ℝ) < n := by positivity
  unfold coord ratio
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have e : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hlt)
    refine le_trans ?_ (neg_le_abs _)
    field_simp
    linarith
  · have e : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from hgt)
    refine le_trans ?_ (le_abs_self _)
    field_simp
    linarith

private def site (i : Fin n → Fin M) : E n :=
  WithLp.toLp 2 (fun j => coord n (i j))

private lemma site_norm (hn : 0 < n) (i : Fin n → Fin M) : ‖site i‖ ≤ 1/2 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by positivity
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin n, (1/4:ℝ) / (n:ℝ)^2 := Finset.sum_le_sum (fun j _ => coord_sq (i j) n)
    _ = (n:ℝ) * ((1/4:ℝ) / (n:ℝ)^2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := by field_simp; linarith

private lemma site_dist (hn : 0 < n) (hM : 0 < M) {i j : Fin n → Fin M} (h : i ≠ j) :
    8 * ratio n M ≤ ‖site i - site j‖ := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (PiLp.norm_apply_le (site i - site j) k)
  rw [Real.norm_eq_abs]
  exact coord_dist hn hM _ _ hk

private lemma contract (hn : 0 < n) (hM : 0 < M) (z : E n) (hz : ‖z‖ ≤ 1/2) :
    ∃ T : D n, Critical.Actor 6 T ∧
      ∀ x ∈ closedBall (0:E n) 1, T x = z + ratio n M • (x - z) := by
  obtain ⟨hp,hq⟩ := ratio_bounds hn hM
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨T,ht,hi,hin,hout⟩ := Critical.Pack.smooth_contraction
    hp (by linarith) z (show (0 : ℝ) < 3 by norm_num)
  refine ⟨T,⟨?_,ht,hi⟩,?_⟩
  · intro x hx
    apply hout x
    intro h
    apply hx
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at h
    linarith [norm_sub_norm_le x z]
  · intro x hx
    apply hin x
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le x z, mem_closedBall_zero_iff.mp hx]

/-- A fixed list of M^n compactly supported smooth actors that contract
the closed unit ball into pairwise disjoint subballs. -/
theorem grid (n M : ℕ) (hn : 0 < n) (hM : 0 < M) :
    ∃ (z : Fin (M^n) → E n) (T : Fin (M^n) → D n),
      (∀ i, Critical.Actor 6 (T i)) ∧
      (∀ i x, x ∈ closedBall (0:E n) 1 → T i x = z i + ratio n M • (x - z i)) ∧
      (∀ i, T i '' closedBall (0:E n) 1 ⊆ closedBall 0 1) ∧
      Pairwise (fun i j => Disjoint (T i '' closedBall (0:E n) 1)
        (T j '' closedBall (0:E n) 1)) := by
  let e : Fin (M^n) ≃ (Fin n → Fin M) :=
    Fintype.equivOfCardEq (by simp)
  let z := fun i => site (e i)
  have hz (i) : ‖z i‖ ≤ 1/2 := site_norm hn _
  choose T ht ha using fun i => contract hn hM (z i) (hz i)
  obtain ⟨hp,hq⟩ := ratio_bounds hn hM
  have small (i) {y : E n} (hy : y ∈ T i '' closedBall (0:E n) 1) :
      ‖y - z i‖ < 2 * ratio n M := by
    obtain ⟨x,hx,rfl⟩ := hy
    rw [ha i x hx, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp.le, mul_comm 2]
    exact mul_lt_mul_of_pos_left
      (by linarith [norm_sub_le x (z i), hz i, mem_closedBall_zero_iff.mp hx]) hp
  refine ⟨z,T,ht,ha,?_,?_⟩
  · intro i y hy
    rw [mem_closedBall_zero_iff]
    linarith [norm_sub_norm_le y (z i), small i hy, hz i]
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hy hy'
    have sep : 8 * ratio n M ≤ ‖z i - z j‖ := site_dist hn hM (e.injective.ne hij)
    have h := norm_sub_le (z i - y) (z j - y)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (z i) y, norm_sub_rev (z j) y] at h
    linarith [small i hy, small j hy']

end HTFamily.G.Packing
