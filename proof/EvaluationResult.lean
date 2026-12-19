import EvaluationCases
/-!
# The integral word evaluation theorem for the first obstruction

For every precision N>4 there is a finite universal template. All occurrences
in a fixed finite selection satisfy the simultaneous low and high estimates.
The template is independent of the two diffeomorphisms, width, scale, and
target derivative order. Matching includes the actual product face.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Slots
open Hopf
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {s₀ s t : ℝ}
  {hs : 0 < s₀} {h : s₀ < s} {k : s < t} {hN : 4 < N}

namespace Template
variable (T : Template ι hs h k hN) (he : t ≤ 1)

/-- Quantifier order for the actual uniform estimate. At each order r, M is
any common C^(r+L) bound on the two original displacements. The second
conclusion allows just the input bound t^4 at that order. -/
def Bounds {I : Type} (α : Template ι hs h k hN) (ht : t ≤ 1) (q : I → α.Row) :=
  ∃ L A : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, ∃ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : Bool → Evaluation.Input ι) (u β : Width.Param),
      u.val * β.val⁻¹^A ≤ δ → (∀ b, Size L (u.val^4) (g b)) →
      (∀ M : ℝ, 0 ≤ M → (∀ b, Size (r+L) M (g b)) →
        ∀ j, let v := α.comparison ht (q j)
             Difference (v.2.1 (sample g u β)) (v.2.2 (sample g u β)) r
               (u.val^v.1 * (C * β.val⁻¹^a * (1+(u.val^4)⁻¹*M)))) ∧
      ((∀ b, Size (r+L) (u.val^4) (g b)) →
        ∀ j, let v := α.comparison ht (q j)
             Difference (v.2.1 (sample g u β)) (v.2.2 (sample g u β)) r
               (u.val^v.1 * (C * β.val⁻¹^a)))

theorem simultaneous (I : Type) [Fintype I] (q : I → T.Row) : T.Bounds he q :=
  actual_estimates (k:=fun j => (T.comparison he (q j)).1)
    (G:=fun j => (T.comparison he (q j)).2.1) (F:=fun j => (T.comparison he (q j)).2.2)
    (fun j => T.rows he (q j))

include T in
theorem regular_product (w : List (Part ι s t N)) :
    Regular t (w.map (render k he)).prod :=
  (Good.prod he (render k he) (T.part_good he) w).1

end Template

/-- The two-alphabet theorem on genuine supported jet bands. The main
inputs are the Euclidean dimension (at least two), the collar levels,
and the precision. The existential quantifier here comes before the
choice of any functions, finite tests or approximation scales. -/
theorem evaluated_words (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (hs : 0 < s₀) (h : s₀ < s) (k : s < t) (he : t ≤ 1) (hN : 4 < N) :
    ∃ T : Template ι hs h k hN,
      Sound T (existence ι) he (firstArg ι) (nextArg ι) (pair_inside ι false) ∧
      (∀ w : List (Part ι s t N), Regular t (w.map (render k he)).prod) ∧
      (∀ (I : Type) [Fintype I] (q : I → T.Row), T.Bounds he q) := by
  obtain ⟨T⟩ := exists_template ι hs h k hN
  exact ⟨T,T.verified he,T.regular_product he,fun I _ => T.simultaneous he I⟩

end HaefligerThurston.Evaluation.Slots
