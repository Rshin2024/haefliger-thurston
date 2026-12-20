import Orbit.BBase
import Orbit.QAction
import Orbit.VInterface

/-! # Reading the selected right column of the marked tensor field -/
noncomputable section
namespace HTOrbit.B
variable {d : Shape} {G : Type} [Group G] [Countable G]
    {F : I d → G} {flatG : G → Prop}

def column (P : Profile d G F flatG) (x : P.X) (v : P.space.O x → ℝ)
    (g : G) (i : I d) (u : P.space.O x) : Tensor d :=
  fun j => ∑' a : P.space.O x, P.K (g,i,j) (P.lift u.val x) (a.val * u.val⁻¹) * v a

def jacAt (P : Profile d G F flatG) (x : P.X) (h : G) (u : P.space.O x) : Matrix d :=
  P.A h (P.lift u.val x).1

def weight (P : Profile d G F flatG) (x : P.X) (u : P.space.O x) : ℝ :=
  P.coeff (P.lift u.val x)

end HTOrbit.B

