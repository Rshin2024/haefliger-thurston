import FiniteDirect.RelationsPolynomial

/-!
# Recovering a face label and its barycentric coordinates from the marks

An increasing endomorphism of a finite ordinal is the identity. In the
full dimension each tested label therefore contributes just its own
monomial, or zero for a different face. On a positive face the unmarked
product is nonzero and the marked products determine every coordinate.
-/
noncomputable section
namespace FiniteDirect.Recovery.Relations.Poly
open FiniteOrderTools Hur FiniteGerms FiniteTransport

variable {A Y : Type} [TopologicalSpace Y] {p q j : ℕ}

private theorem inc_le (v : Inc p q) : p ≤ q := by
  have h := Fintype.card_le_of_injective v v.injective
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact Nat.le_of_succ_le_succ h

private def fullTest (a : A) (v : Inc p q) (o : Option (Fin (p+1))) : Tests A q :=
  ⟨⟨p,Nat.lt_succ_of_le (inc_le v)⟩,a,v,o⟩

open Classical in
private theorem eval_full (f d : C(Δ p,Y)) (x : Parameters p) (o : Option (Fin (p+1))) :
    eval f x d o = if f = d then (∏ i, x i) * o.elim 1 x else 0 := by
  let w : Inc p p := (OrderIso.refl _).toOrderEmbedding
  have hr : restrict f w = f := by
    apply ContinuousMap.ext
    intro y
    exact congrArg f (stdSimplex.map_id_apply y)
  unfold eval
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · rw [hr]
    rfl
  · intro v _ hne
    exact False.elim (hne (DFunLike.coe_injective v.strictMono.eq_id))

private theorem test_equality (g : A → C(Δ q,Y)) (a : A) (v : Inc p q)
    (x : Δ p) (f : C(Δ j,Y)) (y : Δ j)
    (h : marks g (restrict (g a) v) x.val = marks g f y.val)
    (o : Option (Fin (p+1))) :
    (∏ i, x.val i) * o.elim 1 x.val = eval f y.val (restrict (g a) v) o := by
  have h' := congrFun h (fullTest a v o)
  change eval (restrict (g a) v) x.val (restrict (g a) v) o = _ at h'
  rw [eval_full, ite_eq_left rfl] at h'
  exact h'

/-- A nonzero full-face mark requires an embedding into the other face. -/
private theorem dim_le_of_marks (g : A → C(Δ q,Y)) (a : A) (v : Inc p q)
    (x : Δ p) (hx : ∀ i, 0 < x.val i) (f : C(Δ j,Y)) (y : Δ j)
    (h : marks g (restrict (g a) v) x.val = marks g f y.val) : p ≤ j := by
  have hne : eval f y.val (restrict (g a) v) none ≠ 0 := by
    rw [← test_equality g a v x f y h none, Option.elim_none, mul_one]
    exact (Finset.prod_pos fun i _ => hx i).ne'
  unfold eval at hne
  obtain ⟨w,-,-⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact inc_le w

/-- At equal dimensions one recovers the actual face map and point. -/
private theorem recover_full (g : A → C(Δ q,Y)) (a : A) (v : Inc p q)
    (x : Δ p) (hx : ∀ i, 0 < x.val i) (f : C(Δ p,Y)) (y : Δ p)
    (h : marks g (restrict (g a) v) x.val = marks g f y.val) :
    restrict (g a) v = f ∧ x = y := by
  classical
  have hp : (∏ i, x.val i) ≠ 0 := (Finset.prod_pos fun i _ => hx i).ne'
  have e := test_equality g a v x f y h none
  rw [eval_full, Option.elim_none, Option.elim_none, mul_one, mul_one] at e
  have hf : f = restrict (g a) v := by
    by_contra hn
    rw [ite_eq_right hn] at e
    exact hp e
  rw [ite_eq_left hf] at e
  refine ⟨hf.symm, Subtype.ext (funext fun i => ?_)⟩
  have hi := test_equality g a v x f y h (some i)
  rw [eval_full, ite_eq_left hf, Option.elim_some, Option.elim_some, ← e] at hi
  exact mul_left_cancel₀ hp hi

/-- Detection on two ordered, strictly positive supporting faces. -/
theorem positive_detects (g : A → C(Δ q,Y)) (a b : A) (v : Inc p q) (w : Inc j q)
    (x : Δ p) (y : Δ j) (hx : ∀ i, 0 < x.val i) (hy : ∀ i, 0 < y.val i)
    (h : marks g (restrict (g a) v) x.val = marks g (restrict (g b) w) y.val) :
    restrict (g a) v x = restrict (g b) w y := by
  have e : p = j := le_antisymm
    (dim_le_of_marks g a v x hx (restrict (g b) w) y h)
    (dim_le_of_marks g b w y hy (restrict (g a) v) x h.symm)
  subst j
  obtain ⟨hf, he⟩ := recover_full g a v x hx (restrict (g b) w) y h
  rw [hf, he]

end FiniteDirect.Recovery.Relations.Poly
