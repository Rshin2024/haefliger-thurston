import FirstOrder.RData

noncomputable section
namespace HTFirst.R
open FiniteOrderTools.Paths

variable {G : Type} [AddCommGroup G]

def pVal (y : Fam G) (a : Key) : G :=
  if a.l = [] then 0 else
    readPair a.h (((Pos.pos Addr (ℕ →₀ G × G)) (y a.i)) a.l a.i)

def tVal (y : Fam G) (a : Key) : G :=
  if a.h = true ∨ a.l = [] then 0 else
  (-1 : ℤ)^(a.l.length - 1) • (entry y ⟨a.i,a.l,true⟩ -
    if a.i = 0 then 0 else entry y ⟨a.i-1,a.l,true⟩)

end HTFirst.R
