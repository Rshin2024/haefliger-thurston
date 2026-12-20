import Range.MTypes

/-! # Small plots and the bounds required on the input -/

namespace HTRange
open FiniteTransport Critical.Shift Metric Equiv

variable {n r k : ℕ} {M : Marks}

namespace C

def Tiny (x : XObj n r Set.univ k) : Prop :=
  ∃ R : ℝ, ∀ a b, Critical.Small r R (1/4) (x.val.val b * (x.val.val a)⁻¹)

def AllTiny (x : YObj n r M Set.univ k) : Prop :=
  Tiny x.base ∧ ∀ i l, Tiny (x.entry i l)

def AffinePlot (x : XObj n r Set.univ k) : Prop :=
  ∀ s y, x.val.val s y = ∑ i, s.val i • x.val.val (stdSimplex.vertex i) y

end C

structure GoodX (C : ℝ) (x : XObj n r Set.univ k) : Prop where
  support : ∀ s, Supported (closedBall (0 : E n) 1) (x.val.val s)
  jet : ∀ a b : Δ k, ∀ j : ℕ, j ≤ r → ∀ y : E n,
    ‖iteratedFDeriv ℝ j (((x.val.val b * (x.val.val a)⁻¹ : Perm (E n)) : E n → E n) - id) y‖ ≤
      C * dist b a

structure Good (C : ℝ) (x : YObj n r M Set.univ k) : Prop where
  base : GoodX C x.base
  entry : ∀ i l, GoodX C (x.entry i l)

end HTRange
