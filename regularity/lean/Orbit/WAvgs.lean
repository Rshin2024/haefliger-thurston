import Orbit.PMarginal

/-! Finite expectations used in the grid tests. Linearity and exchange of
finite sums hold even for empty indices. Taking the expectation of a
nonzero constant requires a nonempty sample space. -/

noncomputable section
namespace HTOrbit.W
open MeasureTheory

variable {α β : Type} [Fintype α]

lemma avg_congr {f g : α → ℝ} (h : ∀ i, f i = g i) : avg f = avg g :=
  congrArg avg (funext h)

lemma avg_zero : avg (fun _ : α => (0 : ℝ)) = 0 := by
  simp [avg]

lemma avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have hp : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hp.ne']

lemma avg_add (f g : α → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  rw [avg, avg, avg, Finset.sum_add_distrib, add_div]

lemma avg_sub (f g : α → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
  rw [avg, avg, avg, Finset.sum_sub_distrib, sub_div]

lemma avg_neg (f : α → ℝ) : avg (fun i => -f i) = -avg f := by
  rw [avg, avg, Finset.sum_neg_distrib, neg_div]

lemma avg_scale (c : ℝ) (f : α → ℝ) : avg (fun i => c * f i) = c * avg f := by
  rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_const_mul (c : ℝ) (f : α → ℝ) : avg (fun i => c * f i) = c * avg f :=
  avg_scale c f

lemma avg_mul_const (f : α → ℝ) (c : ℝ) : avg (fun i => f i * c) = avg f * c := by
  rw [avg, avg, ← Finset.sum_mul, div_mul_eq_mul_div]

lemma avg_div_const (f : α → ℝ) (c : ℝ) : avg (fun i => f i / c) = avg f / c := by
  simp only [div_eq_mul_inv, avg_mul_const]

lemma avg_finsetSum (s : Finset β) (f : α → β → ℝ) :
    avg (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, avg (fun i => f i j) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]

lemma avg_sum [Fintype β] (f : α → β → ℝ) :
    avg (fun i => ∑ j, f i j) = ∑ j, avg (fun i => f i j) :=
  avg_finsetSum Finset.univ f

lemma avg_prod [Fintype β] (f : α → β → ℝ) :
    avg (fun t : α × β => f t.1 t.2) = avg (fun i => avg (f i)) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  ring

lemma avg_swap [Fintype β] (f : α → β → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
  ring

lemma avg_mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma avg_nonneg {f : α → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

lemma avg_le [Nonempty α] {f : α → ℝ} {b : ℝ} (h : ∀ i, f i ≤ b) : avg f ≤ b :=
  (avg_mono (g := fun _ => b) h).trans_eq (avg_const b)

lemma le_avg [Nonempty α] {f : α → ℝ} {b : ℝ} (h : ∀ i, b ≤ f i) : b ≤ avg f :=
  (avg_const (α := α) b).symm.trans_le (avg_mono h)

lemma abs_avg_le {f g : α → ℝ} (h : ∀ i, |f i| ≤ g i) : |avg f| ≤ avg g := by
  rw [avg, avg, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card α) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => h i)) (Nat.cast_nonneg _)

lemma avg_abs [Nonempty α] {f : α → ℝ} {b : ℝ} (h : ∀ i, |f i| ≤ b) : |avg f| ≤ b :=
  (abs_avg_le (g := fun _ => b) h).trans_eq (avg_const b)

lemma avg_sub_le [Nonempty α] {f g : α → ℝ} {b : ℝ} (h : ∀ i, |f i - g i| ≤ b) :
    |avg f - avg g| ≤ b := by
  rw [← avg_sub]
  exact avg_abs h

section Integral
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma integrable_avg (f : α → X → ℝ) (h : ∀ i, Integrable (f i) μ) :
    Integrable (fun x => avg (fun i => f i x)) μ :=
  (integrable_finsetSum Finset.univ (f := f) (fun i _ => h i)).div_const _

lemma integral_avg (f : α → X → ℝ) (h : ∀ i, Integrable (f i) μ) :
    (∫ x, avg (fun i => f i x) ∂μ) = avg (fun i => ∫ x, f i x ∂μ) := by
  unfold avg
  rw [integral_div, integral_finsetSum Finset.univ (f := f) (fun i _ => h i)]

lemma avg_integral (f : α → X → ℝ) (h : ∀ i, Integrable (f i) μ) :
    avg (fun i => ∫ x, f i x ∂μ) = ∫ x, avg (fun i => f i x) ∂μ :=
  (integral_avg f h).symm

end Integral
end HTOrbit.W
