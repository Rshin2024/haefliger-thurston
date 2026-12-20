import PrefixGradedPiece
/-!
# Closure under multiplication and all spatial derivatives

The exponent of t on outliers refers to the final precision N even
on coefficients at intermediate orders.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open MeasureTheory Smooth Phase Torus Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {P ι : Type} [Fintype ι] [DecidableEq ι] {N a b : ℕ} {s : Parameters P ι N}
    {A B : ℝ} {f g : Fun ι} {p : P}

lemma Piece.mul (u : Piece s p a A f) (v : Piece s p b B g) :
    Piece s p (a+b) (count ι (a*s.H p)*(A*B)) (f*g) := by
  have ha : 0 ≤ a*s.H p := mul_nonneg (Nat.cast_nonneg _) (s.posH p).le
  have hr := u.nn
  have hs := v.nn
  have ht := s.pos p
  have he := convolution ha u.per u.cut.2.2 g
  have hsum (m : ι → ℤ) {D : ℝ} (hD : 0 ≤ D)
      (h : ∀ k ∈ box ι (a*s.H p), ‖hat f k‖ * ‖hat g (m-k)‖ ≤ D) :
      ‖hat (f*g) m‖ ≤ count ι (a*s.H p)*D := by
    rw [he]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun k hk => by rw [norm_mul];exact h k hk)).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (cardinal ι ha) hD
  refine ⟨fun q x => congrArg₂ (· * ·) (u.per q x) (v.per q x),
    fun q h x => congrArg₂ (· * ·) (u.fixed q h x) (v.fixed q h x),
    fun m => ?_,fun m hm => ?_,fun m hm => ?_⟩
  · exact hsum m (mul_nonneg hr hs) fun k _ =>
      mul_le_mul (u.cut.1 k) (v.cut.1 _) (norm_nonneg _) hr
  · rw [mul_left_comm (s.t p ^ _)]
    apply hsum m (by positivity);intro k _
    apply Witness.pair_tail ht.le (s.unit p) hr hs u.cut v.cut
    rwa [add_sub_cancel]
  · rw [he]
    apply Finset.sum_eq_zero;intro k hk
    have h : b*s.H p < ‖m-k‖ := by
      have hc := (box_iff ha).mp hk
      have hx := norm_add_le k (m-k)
      rw [add_sub_cancel] at hx
      rw [Nat.cast_add,add_mul] at hm
      linarith
    rw [v.cut.2.2 _ h,mul_zero]

abbrev Coeff (P ι : Type) [Fintype ι] := P → Fun ι
def Family (s : Parameters P ι N) (a : ℕ) (f : Coeff P ι) :=
  ∃ C, Cost s C ∧ ∀ p, Piece s p a (C p) (f p)

namespace Family
variable {u v : Coeff P ι}

omit [DecidableEq ι] in
lemma zero (s : Parameters P ι N) (a : ℕ) : Family s a 0 :=
  ⟨_,Cost.const s (le_refl 0),fun p => Piece.zero s p a⟩

omit [DecidableEq ι] in
lemma add (h : Family s a u) (k : Family s a v) : Family s a (u+v) := by
  obtain ⟨A,hA,ha⟩ := h;obtain ⟨B,hB,hb⟩ := k
  exact ⟨_,hA.add hB,fun p => (ha p).add (hb p)⟩

omit [DecidableEq ι] in
lemma sub (h : Family s a u) (k : Family s a v) : Family s a (u-v) := by
  obtain ⟨A,hA,ha⟩ := h;obtain ⟨B,hB,hb⟩ := k
  exact ⟨_,hA.add hB,fun p => (ha p).sub (hb p)⟩

omit [DecidableEq ι] in
lemma rat (h : Family s a u) (q : ℚ) : Family s a (q • u) := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨_,(Cost.const s (norm_nonneg (q:ℂ))).mul hA,fun p => (ha p).rat q⟩

omit [DecidableEq ι] in
lemma sum {α : Type} {S : Finset α} {f : α → Coeff P ι}
    (h : ∀ i ∈ S, Family s a (f i)) : Family s a (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact zero s a
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

lemma mul (h : Family s a u) (k : Family s b v) : Family s (a+b) (u*v) := by
  obtain ⟨A,hA,ha⟩ := h;obtain ⟨B,hB,hb⟩ := k
  exact ⟨_,(count_cost s a).mul (hA.mul hB),fun p => (ha p).mul (hb p)⟩

lemma deriv (h : Family s a u) (i : ι) :
    Family s a ((Jets.family P (Smooth.chart ι)).d i u) := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨_,(slope_cost s a).mul hA,fun p => (ha p).deriv i⟩

lemma sup (h : Family s a u) :
    ∃ B, Cost s B ∧ ∀ p x, |value x (u p)| ≤ B p := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨_,(count_cost s a).mul hA,fun p => (ha p).sup⟩

end Family
end HaefligerThurston.Prefix.Graded
