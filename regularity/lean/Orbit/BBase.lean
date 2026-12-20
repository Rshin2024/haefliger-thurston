import Orbit.BEpsBase
import Orbit.QDefs
import Orbit.MBar

/-! # Tensor determinant and a single column of right cocycles -/
noncomputable section
namespace HTOrbit.B
variable {d : Shape}

def coeff (α : I d → Ind d) : ℝ := ∏ l : Fin d.d, eps (d := d) (fun i => α i l)

def detCup (v : I d → Tensor d) : ℝ :=
  ∑ α : I d → Ind d, coeff (d := d) α * ∏ i, v i (α i)

def transport (A : Matrix d) (v : Tensor d) : Tensor d :=
  height d A.det • pull A v

structure Test {G : Type} [Group G] (F : I d → G) (flatG : G → Prop) where
  Q : Type
  ρ : G →* Equiv.Perm Q
  A : G → Q → Matrix d
  pos : ∀ h u, 0 < (A h u).det
  W : G → I d → Q → Tensor d
  law : ∀ g h i u, W (g*h) i u = W h i u + transport (A h u) (W g i (ρ h u))
  sq : ∀ g i j, Summable (fun u => (W g i u j)^2)
  zero : ∀ g, flatG g → ∀ i u, W g i u = 0
  b : Q → ℝ
  hit : ∀ i j u, W (F i) j u = if i = j then b u • axis j else 0
  mass : (∑' u, b u ^ d.n) ≠ 0

end HTOrbit.B

