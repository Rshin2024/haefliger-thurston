import InterpColumns
import Mathlib.Data.Matrix.Basic

/-! The static, finite-dimensional hypotheses and the effects of deleting
a parameter, merging it into the anchor, or merging two moving slots. -/
noncomputable section
namespace HaefligerThurston.Interpolation
variable {k A Γ J W : Type} [Field k] [Ring A] [Algebra k A] [Fintype W] {L : ℕ}

def block (g : Γ → Option J → A) (s : Finset J) (x : Γ) := ∑ j ∈ s, g x (some j)

def words (c : W → k) (w : W → Fin L → Γ) (f : Γ → A) : A :=
  ∑ u, c u • ((List.finRange L).map fun i => f (w u i)).prod

structure Static (g : Γ → Option J → A) (χ : Γ → k)
    (c : W → k) (w : W → Fin L → Γ) : Prop where
  commute : ∀ (i j : Option J), i ≠ j → ∀ x y, Commute (g x i) (g y j)
  anchor : ∀ s : Finset J, ∀ T : Subalgebra k (A × k),
    (∀ x, (g x none + block g s x,χ x) ∈ T) → ((0:A),(1:k)) ∈ T
  image : ∀ s : Finset J, ∀ x, words c w (block g s) * block g s x = block g s x

abbrev Other (j : J) := {i : J // i ≠ j}

variable [DecidableEq J]

/-- No destination means zero; the inner none means one. -/
def remove (g : Γ → Option J → A) (j : J) (o : Option (Option (Other j))) :
    Γ → Option (Other j) → A :=
  fun x i => g x (i.map Subtype.val) + if o = some i then g x (some j) else 0

end HaefligerThurston.Interpolation
