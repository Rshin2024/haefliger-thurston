import Peak.LGate
import Peak.LBins
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The mask sum factors independently over the ordered pairs and
over the individual actors. The formula includes the empty actor type. -/

namespace Peak.Layer
open scoped Classical

variable {ι : Type} [Fintype ι] {q : ℕ}

private theorem unit_mul {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    x*y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1,mul_le_one₀ hx.2 hy.1 hy.2⟩

private theorem unit_prod {α : Type} [Fintype α] {f : α → ℝ}
    (h : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    (∏ i, f i) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (h i).1),
   Finset.prod_le_one (fun i _ => (h i).1) (fun i _ => (h i).2)⟩

theorem value_mem (l : Key ι q) (a : ι → ℝ) (u : ι × ι → ℝ) (b : ℝ) :
    value l a u b ∈ Set.Icc 0 1 :=
  unit_mul (unit_mul (clip_mem _) (unit_prod (fun p => gate_mem (l.1 p) (u p))))
    (unit_prod (fun i => hat_mem (l.2 i).val (a i)))

theorem value_nonzero {l : Key ι q} {a : ι → ℝ} {u : ι × ι → ℝ} {b : ℝ}
    (h : value l a u b ≠ 0) :
    base b ≠ 0 ∧ (∀ p, gate (l.1 p) (u p) ≠ 0) ∧
    (∀ i, hat (l.2 i).val (a i) ≠ 0) := by
  unfold value at h
  rw [mul_ne_zero_iff,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.prod_ne_zero_iff] at h
  exact ⟨h.1.1,fun p => h.1.2 p (Finset.mem_univ _),fun i => h.2 i (Finset.mem_univ _)⟩

theorem sum_value (q : ℕ) (a : ι → ℝ) (u : ι × ι → ℝ) (b : ℝ) :
    (∑ l : Key ι q, value l a u b) =
      base b * (∏ p, ∑ e : Bool, gate e (u p)) *
        ∏ i, ∑ j : Fin (q+1), hat j.val (a i) := by
  rw [Fintype.prod_sum (κ := fun _ : ι × ι => Bool)
      (fun p e => gate e (u p)),
    Fintype.prod_sum (κ := fun _ : ι => Fin (q+1))
      (fun i j => hat j.val (a i))]
  rw [Fintype.sum_prod_type,mul_assoc,Finset.sum_mul_sum]
  simp only [value,Finset.mul_sum,mul_assoc]

theorem sum_le (q : ℕ) (a : ι → ℝ) (u : ι × ι → ℝ) (b : ℝ) :
    (∑ l : Key ι q, value l a u b) ≤ 1 := by
  rw [sum_value]
  have hp (p : ι × ι) : (∑ e : Bool, gate e (u p)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Finset.sum_nonneg (fun _ _ => (gate_mem _ _).1), gate_sum _⟩
  have hi (i : ι) : (∑ j : Fin (q+1), hat j.val (a i)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Finset.sum_nonneg (fun _ _ => (hat_mem _ _).1), hat_sum _ _⟩
  exact (unit_mul (unit_mul (clip_mem (2*b-1)) (unit_prod hp)) (unit_prod hi)).2

theorem sum_full {q : ℕ} {a : ι → ℝ} {u : ι × ι → ℝ} (b : ℝ)
    (ha : ∀ i, 2 * level q ≤ a i) (hu : ∀ p, u p ≤ 1 ∨ 8 ≤ u p) :
    (∑ l : Key ι q, value l a u b) = base b := by
  rw [sum_value, Finset.prod_eq_one (fun p _ => gate_full (u p) (hu p)),
    Finset.prod_eq_one (fun i _ => hat_full (ha i)),mul_one,mul_one]

end Peak.Layer
