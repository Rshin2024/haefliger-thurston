import Peak.Base
import Mathlib.Tactic.Ring

/-! Tensor telescoping for the skew derivative identity. -/

noncomputable section
namespace Peak
open Finset

variable {d : Shape}

/-- The tensor prefix uses T through slot j, with an extra R coordinate. -/
def mix (T R : E d) (a : Ind d) (j : Fin d.d) (k : I d) : ℝ :=
  (∏ l : Fin d.d, if l ≤ j then T (a l) else R (a l)) * R k

private def rest {d : ℕ} (f g : Fin d → ℝ) (j : Fin d) : ℝ :=
  ∏ l ∈ univ.erase j, if l ≤ j then f l else g l

private theorem prodTel {d : ℕ} (f g : Fin d → ℝ) :
    (∏ l, f l) - (∏ l, g l) = ∑ j, rest f g j * (f j - g j) := by
  let P : ℕ → ℝ := fun i => ∏ l : Fin d, if l.val < i then f l else g l
  have h0 : P 0 = ∏ l, g l := by simp [P]
  have hd : P d = ∏ l, f l := by simp [P]
  have step (j : Fin d) : P (j.val + 1) - P j.val = rest f g j * (f j - g j) := by
    have left : P (j.val + 1) = rest f g j * f j := by
      unfold P
      rw [← prod_erase_mul univ _ (mem_univ j)]
      simp only [rest, Nat.lt_succ_iff, Fin.val_fin_le, le_refl, ite_true]
    have right : P j.val = rest f g j * g j := by
      unfold P
      rw [← prod_erase_mul univ _ (mem_univ j), ite_eq_right (lt_irrefl _)]
      congr 1
      apply prod_congr rfl
      intro l hl
      have hne : l ≠ j := (mem_erase.mp hl).1
      have hiff : l.val < j.val ↔ l ≤ j := by
        change l < j ↔ l ≤ j
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩
      simp only [hiff]
    rw [left, right, mul_sub]
  rw [← hd, ← h0, ← sum_range_sub P d,
    ← Fin.sum_univ_eq_sum_range (fun i => P (i + 1) - P i) d]
  exact sum_congr rfl fun j _ => step j

private theorem mix_eq (T R : E d) (a : Ind d) (j : Fin d.d) (k : I d) :
    mix T R a j k = rest (fun l => T (a l)) (fun l => R (a l)) j * T (a j) * R k := by
  unfold mix rest
  rw [← prod_erase_mul univ _ (mem_univ j), ite_eq_left le_rfl]

private theorem mix_update (T R : E d) (a : Ind d) (j : Fin d.d) (k : I d) :
    mix T R (Function.update a j k) j (a j) =
      rest (fun l => T (a l)) (fun l => R (a l)) j * T k * R (a j) := by
  rw [mix_eq, Function.update_self]
  congr 2
  apply prod_congr rfl
  intro l hl
  simp only [Function.update_of_ne (mem_erase.mp hl).1]

/-- Swap the free coordinate with the j-th tensor index. -/
private theorem swapSum (j : Fin d.d) (f : Ind d → I d → ℝ) :
    (∑ a : Ind d, ∑ k : I d, f (Function.update a j k) (a j)) = ∑ a, ∑ k, f a k := by
  let s : Ind d × I d → Ind d × I d := fun p => (Function.update p.1 j p.2, p.1 j)
  have hs : Function.Involutive s := by
    rintro ⟨a,k⟩
    simp [s, Function.update_eq_self]
  let e : Ind d × I d ≃ Ind d × I d := ⟨s, s, hs, hs⟩
  have h := Equiv.sum_comp e (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

private theorem sum_inner (q T : E d) (h : inner ℝ q T = 1) :
    ∑ k, T k * q k = 1 := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using h

private theorem telSlot (F : Tensor d) (T R q : E d)
    (hT : inner ℝ q T = 1) (hR : inner ℝ q R = 1) (j : Fin d.d) :
    (∑ a : Ind d, ∑ k : I d, mix T R a j k *
      (F a * q k - F (Function.update a j k) * q (a j))) =
    ∑ a : Ind d, F a * (rest (fun l => T (a l)) (fun l => R (a l)) j *
      (T (a j) - R (a j))) := by
  have swap :
      (∑ a : Ind d, ∑ k : I d,
        mix T R a j k * (F (Function.update a j k) * q (a j))) =
      ∑ a : Ind d, ∑ k : I d, mix T R (Function.update a j k) j (a j) * (F a * q k) := by
    simpa only [Function.update_self, Function.update_idem, Function.update_eq_self] using
      swapSum j (fun a k => mix T R (Function.update a j k) j (a j) * (F a * q k))
  calc
    _ = (∑ a : Ind d, ∑ k : I d, mix T R a j k * (F a * q k)) -
        (∑ a : Ind d, ∑ k : I d, mix T R a j k *
          (F (Function.update a j k) * q (a j))) := by
            simp_rw [mul_sub, sum_sub_distrib]
    _ = _ := by
      rw [swap, ← sum_sub_distrib]
      apply sum_congr rfl
      intro a _
      let w := rest (fun l => T (a l)) (fun l => R (a l)) j
      calc
        _ = F a * (w * T (a j)) * (∑ k, R k * q k) -
              F a * (w * R (a j)) * (∑ k, T k * q k) := by
          rw [mul_sum, mul_sum]
          congr 1
          · apply sum_congr rfl
            intro k _
            rw [mix_eq]
            dsimp [w]
            ring
          · apply sum_congr rfl
            intro k _
            rw [mix_update]
            dsimp [w]
            ring
        _ = _ := by
          rw [sum_inner q R hR, sum_inner q T hT]
          dsimp [w]
          ring

theorem r_tel (F : Tensor d) (T R q : E d) (hT : inner ℝ q T = 1)
    (hR : inner ℝ q R = 1) :
    dot F (power T) - dot F (power R) =
      ∑ a : Ind d, ∑ j : Fin d.d, ∑ k : I d,
        mix T R a j k * (F a * q k - F (Function.update a j k) * q (a j)) := by
  conv_rhs => rw [sum_comm]
  simp_rw [telSlot F T R q hT hR]
  conv_rhs => rw [sum_comm]
  unfold dot power
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [← mul_sub, prodTel (fun l => T (a l)) (fun l => R (a l)), mul_sum]

private theorem absProdBound {d : ℕ} {C : ℝ} (s : Finset (Fin d)) (f : Fin d → ℝ)
    (h : ∀ l, |f l| ≤ C) : |∏ l ∈ s, f l| ≤ C ^ s.card := by
  rw [abs_prod, ← prod_const]
  exact prod_le_prod (fun l _ => abs_nonneg _) (fun l _ => h l)

private theorem prodLip {d : ℕ} {C L : ℝ} (f g : Fin (d + 1) → ℝ)
    (hC : 0 ≤ C) (hf : ∀ i, |f i| ≤ C) (hg : ∀ i, |g i| ≤ C)
    (hfg : ∀ i, |f i - g i| ≤ L) :
    |(∏ i, f i) - ∏ i, g i| ≤ ((d : ℝ) + 1) * C ^ d * L := by
  rw [prodTel]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (d + 1), C ^ d * L := by
      refine sum_le_sum fun j _ => ?_
      have hr : |rest f g j| ≤ C ^ d := by
        have h := absProdBound (univ.erase j) (fun l => if l ≤ j then f l else g l)
          (C := C) (fun l => by split <;> first | exact hf l | exact hg l)
        simpa [rest, card_erase_of_mem] using h
      rw [abs_mul]
      exact mul_le_mul hr (hfg j) (abs_nonneg _) (pow_nonneg hC _)
    _ = _ := by simp [mul_assoc]

private def entries (T R : E d) (a : Ind d) (j : Fin d.d) (k : I d) : Fin (d.d+1) → ℝ :=
  Fin.cons (R k) (fun l => if l ≤ j then T (a l) else R (a l))

private theorem entriesProd (T R : E d) (a : Ind d) (j : Fin d.d) (k : I d) :
    mix T R a j k = ∏ i, entries T R a j k i := by
  unfold mix entries
  rw [Fin.prod_cons, mul_comm]

private theorem entriesBound {C : ℝ} {T R : E d} (hT : ‖T‖ ≤ C) (hR : ‖R‖ ≤ C)
    (a : Ind d) (j : Fin d.d) (k : I d) (i : Fin (d.d+1)) :
    |entries T R a j k i| ≤ C := by
  have aux {x : E d} (h : ‖x‖ ≤ C) (l : I d) : |x l| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x l).trans h
  cases i using Fin.cases with
  | zero => simpa [entries] using aux hR k
  | succ l =>
    simp only [entries, Fin.cons_succ]
    split
    · exact aux hT _
    · exact aux hR _

theorem r_mix_bound {C : ℝ} {T R : E d} (hC : 1 ≤ C) (hT : ‖T‖ ≤ C)
    (hR : ‖R‖ ≤ C) (a : Ind d) (j : Fin d.d) (k : I d) :
    |mix T R a j k| ≤ C ^ (d.d + 1) := by
  have h := entriesBound hT hR a j k
  have hprod := absProdBound univ (fun l : Fin d.d => entries T R a j k l.succ)
    (C := C) (fun l => h l.succ)
  rw [entriesProd, Fin.prod_univ_succ, abs_mul, pow_succ, mul_comm (C ^ d.d)]
  simp only [card_univ, Fintype.card_fin] at hprod
  exact mul_le_mul (h 0) hprod (abs_nonneg _) (zero_le_one.trans hC)

theorem r_mix_lip {C : ℝ} {T R T' R' : E d} (hC : 1 ≤ C) (hT : ‖T‖ ≤ C)
    (hR : ‖R‖ ≤ C) (hT' : ‖T'‖ ≤ C) (hR' : ‖R'‖ ≤ C)
    (a : Ind d) (j : Fin d.d) (k : I d) :
    |mix T R a j k - mix T' R' a j k| ≤
      ((d.d : ℝ) + 1) * C ^ d.d * (dist T T' + dist R R') := by
  rw [entriesProd, entriesProd]
  refine prodLip _ _ (zero_le_one.trans hC)
    (entriesBound hT hR a j k) (entriesBound hT' hR' a j k) ?_
  have ht (l : I d) : |T l - T' l| ≤ dist T T' + dist R R' := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le T T' l).trans (le_add_of_nonneg_right dist_nonneg)
  have hr (l : I d) : |R l - R' l| ≤ dist T T' + dist R R' := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le R R' l).trans (le_add_of_nonneg_left dist_nonneg)
  intro i
  cases i using Fin.cases with
  | zero => simpa [entries] using hr k
  | succ l =>
    simp only [entries, Fin.cons_succ]
    split
    · exact ht _
    · exact hr _

end Peak
