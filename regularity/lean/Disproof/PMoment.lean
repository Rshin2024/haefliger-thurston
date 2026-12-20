import Disproof.PConditional
import Disproof.PHoeffding
import Disproof.PUnion

/-! The bounded-differences estimate on the finite product, with a simultaneous
choice for any finite list of real observables. All averages are finite sums. -/
noncomputable section
namespace HTNegative.P

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]

/-- One independent uniform coordinate contributes at most (t d)^2
to the logarithm of the exponential-moment bound. -/
theorem add_one_exp (f : Ω → ℝ) (d t B c : ℝ)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hsmall : t * d ≤ 1)
    (h : ∀ x y, |f x - f y| ≤ d) :
    avg (fun a => Real.exp (B + t * (f a - c))) ≤
      Real.exp (B + (t*d)^2 + t * (avg f - c)) := by
  have split (a : Ω) :
      Real.exp (B + t * (f a - c)) =
        Real.exp (B + t * (avg f - c)) * Real.exp (t * (f a - avg f)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [split]
  rw [avg_mul]
  refine (mul_le_mul_of_nonneg_left (one_exp_le f d t hd ht hsmall h)
    (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Integrate the revealed coordinates one by one. -/
theorem conditional_exp_bound (f : (I → Ω) → ℝ) (d t c : ℝ)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hsmall : t * d ≤ 1)
    (h : ∀ a b i, (∀ j, j ≠ i → a j = b j) → |f a - f b| ≤ d)
    (s : Finset I) (x : I → Ω) :
    cond s (fun y => Real.exp (t * (f y - c))) x ≤
      Real.exp ((s.card : ℝ) * (t*d)^2 + t * (cond s f x - c)) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [cond_empty, cond_empty]
    simp
  | @insert i s hi ih =>
    rw [cond_insert s i hi, cond_insert s i hi]
    let z : Ω → ℝ := fun a => cond s f (Function.update x i a)
    have hz : ∀ a b, |z a - z b| ≤ d := cond_osc s f d h x i
    calc
      _ ≤ avg (fun a => Real.exp ((s.card : ℝ) * (t*d)^2 + t * (z a - c))) :=
        avg_mono (fun a => ih (Function.update x i a))
      _ ≤ Real.exp ((s.card : ℝ) * (t*d)^2 + (t*d)^2 + t * (avg z - c)) :=
        add_one_exp z d t _ c hd ht hsmall hz
      _ = _ := by
        rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem bounded_differences (f : (I → Ω) → ℝ) (d t : ℝ)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hsmall : t * d ≤ 1)
    (h : ∀ a b i, (∀ j, j ≠ i → a j = b j) → |f a - f b| ≤ d) :
    avg (fun x => Real.exp (t * (f x - avg f))) ≤
      Real.exp ((Fintype.card I : ℝ) * (t*d)^2) := by
  obtain ⟨x⟩ : Nonempty (I → Ω) := inferInstance
  simpa only [cond_univ, Finset.card_univ, sub_self, mul_zero, add_zero] using
    conditional_exp_bound f d t (avg f) hd ht hsmall h Finset.univ x

/-- The union bound for both deviations of every test. -/
theorem simultaneous {T : Type} [Fintype T] (f : T → (I → Ω) → ℝ)
    (d t ε : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t) (hsmall : t * d ≤ 1)
    (h : ∀ j a b i, (∀ l, l ≠ i → a l = b l) → |f j a - f j b| ≤ d)
    (htests : 2 * (Fintype.card T : ℝ) *
      Real.exp ((Fintype.card I : ℝ) * (t*d)^2) < Real.exp (t * ε)) :
    ∃ x, ∀ j, |f j x - avg (f j)| ≤ ε := by
  refine choose_of_exps f t ε _ ht
    (fun j => bounded_differences (f j) d t hd ht hsmall (h j)) ?_ htests
  intro j
  let g : (I → Ω) → ℝ := fun x => - f j x
  have hg (a b : I → Ω) (i : I) (hab : ∀ l, l ≠ i → a l = b l) :
      |g a - g b| ≤ d := by
    simpa only [g, neg_sub_neg, abs_sub_comm (f j b)] using h j a b i hab
  have he : avg g = -avg (f j) := by
    simp only [avg, g, Finset.sum_neg_distrib, neg_div]
  have hp := bounded_differences g d t hd ht hsmall hg
  simpa only [he, g, neg_sub_neg] using hp

end HTNegative.P
