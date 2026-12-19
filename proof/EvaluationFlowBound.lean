import EvaluationTop
/-!
# All-order smooth flow estimates with one smallness threshold

The top spatial derivative is absorbed by its maximum over the unit time
interval. The same smallness condition works for every order. All other
constants are obtained by addition and multiplication only.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Set
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Field ι} {r m : ℕ} {z s H A U : ℝ}

lemma jet_identity (j i : ι) (l : List ι) (x : Space ι) :
    |jet ((Smooth.chart ι).coord j) x (i::l)| ≤ 1 := by
  rw [jet_cons]
  change |jet ((Smooth.chart ι).d i ((Smooth.chart ι).coord j)) x l| ≤ 1
  rw [(Smooth.chart ι).onCoord]
  split
  · cases l with
    | nil => simp
    | cons k l => rw [jet_cons, Derivation.map_one_eq_zero]; simp [jet]
  · simp [jet]

def height (ι : Type) [Fintype ι] (A : ℝ) : ℕ → ℝ
  | 0 => 0
  | r+1 => height ι A r + 2 + 2 * Map.tailCost ι r A (height ι A r)

omit [DecidableEq ι] in
lemma height_nn (ι : Type) [Fintype ι] (hA : 0 ≤ A) (r : ℕ) : 0 ≤ height ι A r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [height]
    have e := Map.tailCost_nn ι r hA ih
    positivity

lemma absorb {c t M B W : ℝ} (h : M-1 ≤ t*M+c*W)
    (ht : t ≤ 1/2) (hm : 0 ≤ M) (hW : 1 ≤ W) (hB : 0 ≤ B) :
    M ≤ (B+2+2*c) * W := by
  nlinarith [mul_le_mul_of_nonneg_right ht hm, mul_nonneg hB (zero_le_one.trans hW)]

namespace Flow
variable (Φ : Flow z X)

def stage (s : ℝ) : Map ι := ⟨Φ.map s, Φ.slice s⟩

theorem coord_max (l : List ι) (x : Space ι) (i : ι) :
    ∃ j : ι, ∃ s ∈ Icc (0:ℝ) 1,
      ∀ k : ι, ∀ t ∈ Icc (0:ℝ) 1, |jet ((Φ.stage t).coord k) x l| ≤
        |jet ((Φ.stage s).coord j) x l| := by
  let f := fun (j : ι) s => |jet ((Φ.stage s).coord j) x l|
  have hc (j : ι) : Continuous (f j) := by
    have hh := (mixed_smooth (Φ.pull_smooth ((Smooth.chart ι).coord j)) l).continuous
    exact (hh.comp (continuous_id.prodMk continuous_const)).abs
  have hm (j : ι) := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) (hc j).continuousOn
  choose a ha ma using hm
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => f k (a k))
    ⟨i, Finset.mem_univ _⟩
  exact ⟨j,a j,ha j,fun k _ ht => (ma k ht).trans (hj k (Finset.mem_univ _))⟩

lemma coord_velocity (l : List ι) (x : Space ι) (j : ι) (s : ℝ) :
    HasDerivAt (fun t => jet ((Φ.stage t).coord j) x l)
      (-z * jet ((Φ.stage s).pull (X j)) x l) s := by
  have h := Φ.pull_mixed ((Smooth.chart ι).coord j) l s x
  rw [act_coord] at h
  exact h

lemma coord_start (j : ι) : (Φ.stage 0).coord j = (Smooth.chart ι).coord j :=
  Φ.pull_start _

theorem jac_below (hH : 1 ≤ H) (hz : |z| ≤ 1) (hA : 0 ≤ A)
    (low : |z| * Fintype.card ι * U ≤ 1/2)
    (hd : ∀ i j x, |value x (d i (X j))| ≤ U)
    (hh : ∀ j, All H r (m+1) A (X j)) (x : Space ι) :
    ∀ s ∈ Icc (0:ℝ) 1, (Φ.stage s).Below H r m (height ι A r) x := by
  induction r with
  | zero => intro _ _ _ _ _ h;omega
  | succ r ih =>
    let B := height ι A r
    let T := Map.tailCost ι r A B
    have hB := height_nn ι hA r
    have hT := Map.tailCost_nn ι r hA hB
    have hW := one_le_pow₀ hH (n:=r-m)
    have lower := ih (fun j y => (hh j y).down (Nat.le_succ _))
    intro s hs i b l hl
    by_cases he : l.length < r
    · apply (lower s hs i b l he).trans
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (one_le_pow₀ hH))
      rw [height]
      linarith
    have el : l.length = r := by omega
    subst r
    obtain ⟨j,u,hu,hmax⟩ := Φ.coord_max (i::l) x i
    let M := |jet ((Φ.stage u).coord j) x (i::l)|
    have hM : 0 ≤ M := abs_nonneg _
    have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        |-z * jet ((Φ.stage t).pull (X j)) x (i::l)| ≤
        (|z| * Fintype.card ι * U) * M + T * H^(l.length-m) := by
      have hq := Map.top_bound hH hB i l (hh j _) (fun k => hd k j _)
        (lower t ht) (fun k => hmax k t ht)
      rw [abs_mul, abs_neg]
      apply (mul_le_mul_of_nonneg_left hq (abs_nonneg z)).trans
      rw [mul_add]
      have hp := mul_le_of_le_one_left (mul_nonneg hT (zero_le_one.trans hW)) hz
      dsimp [M, T, B]
      linarith
    have heq := unit_mvt (fun t _ => Φ.coord_velocity (i::l) x j t) hv hu
    rw [Φ.coord_start] at heq
    have hx := (abs_sub_abs_le_abs_sub _ _).trans heq
    have ha : M-1 ≤ (|z| * Fintype.card ι * U) * M + T * H^(l.length-m) :=
      (sub_le_sub_left (jet_identity j i l x) M).trans hx
    rw [←jet_cons]
    exact (hmax b s hs).trans (absorb ha low hM hW hB)

end Flow
end HaefligerThurston.Evaluation
