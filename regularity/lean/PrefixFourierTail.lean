import PrefixFourier
/-!
# Dyadic summation with the sharp bandwidth exponent

A direct shell count avoids any constant depending on a lattice cutoff.
The convergence argument is used at a fixed order only.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℝ} {q : ℕ}

def box (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℝ) :=
  Fintype.piFinset (fun _ : ι => Finset.Icc (-⌊L⌋ : ℤ) ⌊L⌋)

lemma mem_box {n : ι → ℤ} (hn : ‖freq n‖ ≤ L) : n ∈ box ι L := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have he : |(n i:ℝ)| ≤ L := by
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (freq n) i).trans hn
  rw [Finset.mem_Icc,←abs_le,Int.le_floor,Int.cast_abs]
  exact he

lemma count_box (ι : Type) [Fintype ι] [DecidableEq ι] (hL : 1 ≤ L) :
    ((box ι L).card:ℝ) ≤ (3*L)^Fintype.card ι := by
  have h : 0 ≤ ⌊L⌋ := Int.floor_nonneg.mpr (by linarith)
  rw [box,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Int.card_Icc,Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  have he : ((⌊L⌋+1 - -⌊L⌋:ℤ).toNat:ℝ) = (⌊L⌋:ℝ)+1 - -(⌊L⌋:ℝ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast;ring
  rw [he]
  linarith [Int.floor_le L]

lemma shell (hL : 1 ≤ L) (hq : Fintype.card ι < q) (s : Finset (ι → ℤ))
    (h : ∀ n ∈ s, L < ‖freq n‖ ∧ ‖freq n‖ ≤ 2*L) :
    ∑ n ∈ s, ‖freq n‖⁻¹^q ≤ 6^Fintype.card ι * L⁻¹^(q-Fintype.card ι) := by
  have hc : s ⊆ box ι (2*L) := fun n hn => mem_box (h n hn).2
  have e : (s.card:ℝ) ≤ (3*(2*L))^Fintype.card ι :=
    (Nat.cast_le.mpr (Finset.card_le_card hc)).trans (count_box _ (by linarith))
  have hu (n) (hn : n ∈ s) : ‖freq n‖⁻¹^q ≤ L⁻¹^q := by
    apply pow_le_pow_left₀ (by positivity)
    exact (inv_le_inv₀ ((zero_lt_one.trans_le hL).trans (h n hn).1) (by positivity)).mpr
      (h n hn).1.le
  apply (sum_le_card_nsmul _ _ _ hu).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ L⁻¹^q)).trans
  rw [show 3*(2*L)=6*L by ring,mul_pow,mul_assoc]
  have h₀ : L ≠ 0 := by positivity
  conv_lhs => arg 2;arg 2;arg 2;rw [←Nat.add_sub_of_le hq.le]
  rw [pow_add,←mul_assoc (L^_),inv_pow, mul_inv_cancel₀ (pow_ne_zero _ h₀),one_mul]

lemma shell_sum_aux (hL : 1 ≤ L) (hq : Fintype.card ι < q) (m : ℕ) (s : Finset (ι → ℤ))
    (h : ∀ n ∈ s, L < ‖freq n‖ ∧ ‖freq n‖ ≤ 2^m*L) :
    ∑ n ∈ s, ‖freq n‖⁻¹^q ≤ 2 * 6^Fintype.card ι * L⁻¹^(q-Fintype.card ι) := by
  induction m generalizing L s with
  | zero =>
    have he : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn;have e := h n hn
      simpa using (not_lt_of_ge e.2 (by simpa using e.1))
    rw [he,sum_empty];positivity
  | succ m ih =>
    rw [←sum_filter_add_sum_filter_not s (fun n => ‖freq n‖ ≤ 2*L)]
    apply (add_le_add
      (shell hL hq _ (fun n hn => ⟨(h n (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩))
      (ih (L:=2*L) (by linarith) _ (fun n hn =>
        ⟨lt_of_not_ge (mem_filter.mp hn).2,by
          rw [←mul_assoc,←pow_succ];exact (h n (mem_filter.mp hn).1).2⟩))).trans
    have he : (2*L)⁻¹^(q-Fintype.card ι) ≤ (1/2:ℝ)*L⁻¹^(q-Fintype.card ι) := by
      rw [mul_inv,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using pow_le_pow_of_le_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
        (by norm_num) (show 1 ≤ q-Fintype.card ι by omega)
    have hh := mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ 2 * (6:ℝ)^Fintype.card ι)
    linarith

def tail (L : ℝ) (q : ℕ) (n : ι → ℤ) := if L < ‖freq n‖ then ‖freq n‖⁻¹^q else 0

omit [DecidableEq ι] in
lemma tail_nonneg (L : ℝ) (q : ℕ) (n : ι → ℤ) : 0 ≤ tail L q n := by
  unfold tail;split <;> positivity

lemma finite_tail (hL : 1 ≤ L) (hq : Fintype.card ι < q) (s : Finset (ι → ℤ)) :
    ∑ n ∈ s, tail L q n ≤ 2 * 6^Fintype.card ι * L⁻¹^(q-Fintype.card ι) := by
  obtain ⟨M,hM⟩ := (s.finite_toSet.image (fun n => ‖freq n‖)).exists_le
  obtain ⟨m,_,hm⟩ := exists_nat_pow_near (le_max_left 1 M) (by norm_num : (1:ℝ)<2)
  unfold tail
  rw [←sum_filter]
  apply shell_sum_aux hL hq (m+1)
  intro n hn
  refine ⟨(mem_filter.mp hn).2,?_⟩
  apply (hM _ ⟨n,(mem_filter.mp hn).1,rfl⟩).trans
  exact (le_max_right _ _).trans (hm.le.trans (le_mul_of_one_le_right (by positivity) hL))

omit [DecidableEq ι] in
theorem tail_total (hL : 1 ≤ L) (hq : Fintype.card ι < q) :
    Summable (tail (ι:=ι) L q) ∧
      ∑' n : ι → ℤ, tail L q n ≤ 2 * 6^Fintype.card ι * L⁻¹^(q-Fintype.card ι) := by
  classical
  have h := summable_of_sum_le (tail_nonneg L q) (finite_tail hL hq)
  exact ⟨h,h.tsum_le_of_sum_le (finite_tail hL hq)⟩

end HaefligerThurston.Prefix.Phase
