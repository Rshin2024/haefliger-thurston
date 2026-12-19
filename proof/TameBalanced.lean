import TameTree

/-! Same-order high bounds on unrestricted-length words of sufficiently
small letters. The low smallness test makes no reference to r. -/
noncomputable section
namespace HaefligerThurston.Tame
open HaefligerThurston.Rapid HaefligerThurston.Factor HaefligerThurston.Hopf.Rewrite
open MeasureTheory Factor.Coordinates Factor.Concrete Metric
variable {I : Type} [Fintype I] [DecidableEq I] {μ : Measure (Space I)}
    {g : Diff (Space I)} {r d n : ℕ} {a b : ℝ} (c : Calculus μ)

lemma balanced (hr : core I ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (k : c.W * (mult c (core I) d * a) ≤ 1)
    (l : List (Diff (Space I))) (le : l.length ≤ 2^d)
    (p : ∀ g ∈ l, OrInverse (control μ r a b) g) :
    control μ r (mult c (core I) d * a) (mult c r d * b) l.prod := by
  have hw := zero_le_one.trans c.hW
  induction d generalizing l with
  | zero =>
    cases l with
    | nil => exact control.one (mul_nonneg (mult_nn ..) ha) (mul_nonneg (mult_nn ..) hb)
    | cons g l =>
      have e : l = [] := List.length_eq_zero_iff.mp (by simpa using le)
      subst l
      rw [List.prod_singleton]
      exact leaf c hr (p g (List.mem_cons_self ..)) ha hb
        ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha (mult_ge ..)) hw).trans k)
  | succ d ih =>
    have k' : c.W * (mult c (core I) d * a) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mult_increasing c _ (Nat.le_succ d)) ha) hw).trans k
    have u := ih k' (l.take (2^d)) (by rw [List.length_take];exact min_le_left _ _)
      (fun _ h => p _ (List.mem_of_mem_take h))
    have v := ih k' (l.drop (2^d)) (by rw [List.length_drop];rw [pow_succ] at le;omega)
      (fun _ h => p _ (List.mem_of_mem_drop h))
    have e := branch c hr k' u v
    rw [← List.prod_append,List.take_append_drop] at e
    exact e

theorem expressions {A : Diff (Space I) → Prop} (hr : core I ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (k : c.W * (mult c (core I) d * a) ≤ 1)
    (l : Bounded A n g) (hn : n ≤ 2^d) (p : ∀ g, A g → control μ r a b g) :
    sob μ r g ≤ mult c r d * b := by
  obtain ⟨w,hw,e,h⟩ := letters l
  have v := balanced c hr ha hb k w (hw.trans hn) (fun g hg => (h _ hg).imp (p _) (p _))
  rw [e] at v
  exact v.2.2

end HaefligerThurston.Tame
