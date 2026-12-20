import FirstOrder.LAction

/-! Reading an isotopy at the two parameters of a transport. -/
noncomputable section
namespace HTFirst.Local
open FiniteTransport
open scoped ContDiff

variable {n k : ℕ} {I : Type}

def Time (t : Δ k → ℝ) : Prop :=
  ∃ F : Parameters k → ℝ, ContDiff ℝ 1 F ∧ ∀ x : Δ k, F x.val = t x

def walk (A : Actor n I) (t : Δ k → ℝ) (i : I) (u : Row n k) : Data n k :=
  fun a b x => A.path i (t b) (u.val a b ((A.path i (t a)).symm x))

end HTFirst.Local
