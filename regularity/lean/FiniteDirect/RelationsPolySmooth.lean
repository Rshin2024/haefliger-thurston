import FiniteDirect.RelationsPolynomial

/-! All face-label tests are polynomial functions of the ambient coordinates. -/
noncomputable section
namespace FiniteDirect.Recovery.Relations.Poly
open FiniteTransport
open scoped ContDiff

variable {A Y : Type} [TopologicalSpace Y] {p q j : ℕ}

theorem monomial_smooth (v : Inc p j) (a : Option (Fin (p+1))) :
    ContDiff ℝ ∞ (monomial v a) := by
  have h (i : Fin (p+1)) : ContDiff ℝ ∞ (fun x : Parameters j => x (v i)) :=
    (ContinuousLinearMap.proj (v i) : Parameters j →L[ℝ] ℝ).contDiff
  unfold monomial
  apply ContDiff.mul
  · exact contDiff_prod fun i _ => h i
  · cases a with
    | none => exact contDiff_const
    | some i => exact h i

theorem eval_smooth (f : C(Δ j,Y)) (d : C(Δ p,Y)) (a : Option (Fin (p+1))) :
    ContDiff ℝ ∞ (fun x => eval f x d a) := by
  classical
  unfold eval
  apply ContDiff.sum
  intro v _
  by_cases he : restrict f v = d
  · simp only [he, ite_true]
    exact monomial_smooth v a
  · simp only [he, ite_false]
    exact contDiff_const

/-- The equality test in each summand is independent of the ambient coordinates. -/
theorem marks_smooth [Fintype A] (g : A → C(Δ q,Y)) (f : C(Δ j,Y)) :
    ContDiff ℝ ∞ (marks g f) := by
  apply contDiff_pi.mpr
  exact fun t => eval_smooth f (restrict (g t.2.1) t.2.2.1) t.2.2.2

end FiniteDirect.Recovery.Relations.Poly

