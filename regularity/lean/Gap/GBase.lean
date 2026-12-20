import Gap.Base

/-! # Interval averages and Haar vectors in real L² -/
noncomputable section
namespace Gap
open MeasureTheory
open scoped InnerProductSpace

def indIco (a b : ℝ) : H :=
  indicatorConstLp (s := Set.Ico a b) 2 measurableSet_Ico measure_Ico_lt_top.ne (1 : ℝ)

def interval (N u : ℝ) : H := N • indIco u (u+1/N)

def haarℓ (N u : ℝ) : H :=
  Real.sqrt N • (indIco u (u+1/(2*N)) - indIco (u+1/(2*N)) (u+1/N))

def mean (N : ℝ) (x : H) (u : ℝ) : ℝ :=
  N * ∫ t in Set.Ico u (u+1/N), x t

def B (N : ℝ) (x y : H) : ℝ :=
  ∫ u, mean N x u * mean N y u

def C (N : ℝ) (x y : H) : ℝ :=
  N * ∫ u, cut u * ⟪x,haarℓ N u⟫_ℝ * ⟪y,haarℓ N u⟫_ℝ

end Gap
