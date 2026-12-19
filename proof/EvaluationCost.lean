import EvaluationHigh
/-!
# Polynomial dependence on the width
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Width

def Cheap (b : Param → ℝ) :=
  (∀ p, 0 ≤ b p) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ a : ℕ, ∀ p, b p ≤ C * (p.val⁻¹)^a

namespace Cheap
variable {b c : Param → ℝ}

lemma width (p : Param) : 1 ≤ p.val⁻¹ := one_le_inv₀ p.property.1 |>.mpr p.property.2

lemma nn (h : Cheap b) (p : Param) : 0 ≤ b p := h.1 p

lemma const {C : ℝ} (h : 0 ≤ C) : Cheap (fun _ => C) :=
  ⟨fun _ => h, C, h, 0, by simp⟩

lemma monomial {C : ℝ} (hC : 0 ≤ C) (a : ℕ) : Cheap (fun p => C * p.val⁻¹^a) :=
  ⟨fun p => mul_nonneg hC (zero_le_one.trans (one_le_pow₀ (width p))), C, hC, a, fun _ => le_rfl⟩

lemma add (h : Cheap b) (k : Cheap c) : Cheap (fun p => b p + c p) := by
  obtain ⟨hb, C,hC, a,ha⟩ := h
  obtain ⟨hc, D,hD, d,hd⟩ := k
  refine ⟨fun p => add_nonneg (hb p) (hc p), C+D, add_nonneg hC hD, max a d, fun p => ?_⟩
  rw [add_mul]
  exact add_le_add ((ha p).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (width p) (le_max_left _ _)) hC))
    ((hd p).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (width p) (le_max_right _ _)) hD))

lemma mul (h : Cheap b) (k : Cheap c) : Cheap (fun p => b p * c p) := by
  obtain ⟨hb,C,hC,a,ha⟩ := h
  obtain ⟨hc,D,hD,d,hd⟩ := k
  refine ⟨fun p => mul_nonneg (hb p) (hc p), C*D, mul_nonneg hC hD, a+d, fun p => ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (ha p) (hd p) (hc p) ((hb p).trans (ha p))

lemma sum {I : Type} {g : I → Param → ℝ} {s : Finset I} (h : ∀ i ∈ s, Cheap (g i)) :
    Cheap (fun p => ∑ i ∈ s, g i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact const le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma common {I : Type} [Fintype I] {P : I → (Param → ℝ) → Prop}
    (h : ∀ i, ∃ b, Cheap b ∧ P i b)
    (up : ∀ i b c, P i b → (∀ p, b p ≤ c p) → P i c) :
    ∃ b, Cheap b ∧ ∀ i, P i b := by
  choose g hg hp using h
  refine ⟨_, sum (s:=Finset.univ) (fun i _ => hg i), fun i => up i (g i) _ (hp i) ?_⟩
  intro p
  exact Finset.single_le_sum (f:=fun i => g i p) (fun j _ => (hg j).nn p) (Finset.mem_univ _)

variable (ι : Type) [Fintype ι]

lemma comp (h : Cheap b) (r : ℕ) : Cheap (fun p => Map.cost ι (b p) r) := by
  induction r with
  | zero => exact const zero_le_one
  | succ r ih =>
    exact (const zero_le_one).add (((const (by positivity : 0 ≤ (Fintype.card ι:ℝ)*2^r)).mul h).mul ih)

lemma tail (h : Cheap b) (k : Cheap c) (r : ℕ) :
    Cheap (fun p => Map.tailCost ι r (b p) (c p)) :=
  (((const (by positivity : 0 ≤ (Fintype.card ι:ℝ)*2^r)).mul h).mul (comp ι k r)).mul k

lemma height (h : Cheap b) (r : ℕ) :
    Cheap (fun p => Evaluation.height ι (b p) r) := by
  induction r with
  | zero => exact const le_rfl
  | succ r ih =>
    exact (ih.add (const (by norm_num))).add ((const (by norm_num)).mul (tail ι h ih r))

lemma flow (h : Cheap b) (k : Cheap c) (r : ℕ) :
    Cheap (fun p => flowCost ι r (b p) (c p)) :=
  k.mul (comp ι (height ι h r) r)

lemma op (h : Cheap b) (k : Cheap c) (r n : ℕ) :
    Cheap (fun p => opCost ι (b p) (c p) r n) := by
  induction n generalizing r with
  | zero => exact k
  | succ n ih =>
    exact (const (by positivity : 0 ≤ (Fintype.card ι:ℝ))).mul
      ((const (by positivity : 0 ≤ (2:ℝ)^r)).mul (h.mul (ih (r+1))))

end Cheap
end HaefligerThurston.Evaluation
