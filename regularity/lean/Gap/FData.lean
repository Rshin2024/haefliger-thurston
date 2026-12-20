import Gap.Targets

/-! # Arithmetic decomposition of the even alternating word -/
noncomputable section
namespace Gap

variable {I : Type}

namespace F

def Div (q : ℤ) (X : Mat ℤ) : Prop := ∃ Z, X = Mat.scale q Z

def letter (M : I → Mat ℤ) (s : Bool) (i : I) : Mat ℤ :=
  if s then (M i).adj else M i

end F

structure WordData [Fintype I] (p j : ℕ) (M : I → Mat ℤ) (X : ℝ) where
  v : (Fin (2*j) → I) → ℕ
  Z : (Fin (2*j) → I) → Mat ℤ
  vle : ∀ l, v l ≤ j
  det : ∀ l, (Z l).det = (p : ℤ)^(2*v l)
  norm_eq : ∀ l, (word M (2*j) true l).normalize ((p : ℝ)^j) =
    (Z l).normalize ((p : ℝ)^(v l))
  bound : ∀ l, ((Z l).normalize ((p : ℝ)^(v l))).Bound X
  prob : ∀ (u : ℕ) (Y : Mat ℤ),
    (((Finset.univ.filter fun l => v l = u ∧ Z l = Y).card : ℕ) : ℝ) /
        (Fintype.card (Fin (2*j) → I) : ℝ) ≤ X / ((p:ℝ)^j * (p:ℝ)^u)

end Gap

