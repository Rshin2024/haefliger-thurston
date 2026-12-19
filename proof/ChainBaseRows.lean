import ChainShift

/-! The complete time-cone matrix, equipped with term counts,
frequency data and estimates in actual torus charts. -/
noncomputable section
namespace HaefligerThurston.Localize
open Smooth Fourier Fourier.Tower Fourier.Tower.Round Wall
open Refinement Refinement.Tuples Finsupp Telescope
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n m k p t a r : ℕ} {b : Bootstrap.Parameters} {Q : Plan ι b} {τ : Trace Q J} {ν : J}
    {D : Gate ι Q.d t} {V : Set (Space ι)}

namespace Certificate
variable (c : Certificate τ ν D)

variable {x : Normal (Actual ι)} (e : Diagram.BoundsInLimit (τ.path ν) x)


include c in
lemma all_rows (i : (Diagram.ladder (τ.path ν)).Index) (h : (tags τ ν i).active) :
    Terms (rowAt τ ν D i) (totalPrice τ ν ((Diagram.ladder (τ.path ν)).time i))
      ((Diagram.ladder (τ.path ν)).row i) := by
  cases i with
  | level n i =>
    exact (c.at_level (n:=n) (i:=i) h).enlarge
      ((show Gauge.cost τ (ν,n) ≤ priceAt τ ν n by unfold priceAt;omega).trans (paid ..))
  | shift n i => exact (c.at_shift (n:=n) (i:=i) h).enlarge (paid ..)

def control (c : Certificate τ ν D) (e : Diagram.BoundsInLimit (τ.path ν) x) : Control D (Diagram.beginAt e) where
  label := tags τ ν
  price := totalPrice τ ν
  mono := price_mono τ ν
  root := ((τ.path ν).live 0).root
  start _ := rfl
  budget := tag_budget _ _
  row i h _ := c.all_rows i h

include c e in
lemma beginning : ((c.control e).label (Diagram.beginAt e).root).walls ⊆ primaryWalls ι Q.d :=
  Set.empty_subset _

def counts (m : ℕ) :=
  Cut.entry (Diagram.ladder (τ.path ν)).degree ((c.control e).bill 0 m) (Q.d+1)

lemma atomic {n : ℕ} (w : n<m) {i : (τ.frame (ν,n)).index}
    {d : ℕ} {y : Gauge.Tag ι} (g : (τ.frame (ν,n)).h i+d=Q.d+1)
    (h : verticalTest (Q:=Q) D n (τ.frame (ν,n)) i d y) :
    c.counts e m (single (.level n i) (Diagram.orbit _ y)) :=
  ⟨.level n i,d,_,g,⟨h.1,w.le,D.starts (by omega) (Nat.le_refl n) h.2.2 h.2.1⟩,rfl⟩

lemma suspended {n : ℕ} (w : n<m) {i : (τ.frame (ν,n+1)).index}
    {d : ℕ} {y : Gauge.Tag ι} (g : (τ.frame (ν,n+1)).h i+d=Q.d)
    (h : verticalTest (Q:=Q) D n (τ.frame (ν,n+1)) i d y) :
    c.counts e m (single (.shift n i) (Diagram.orbit _ y)) := by
  refine ⟨.shift n i,d,_,?_,⟨h.1,w.le,D.starts (by omega) (Nat.le_refl n) h.2.2 h.2.1⟩,rfl⟩
  change (τ.frame (ν,n+1)).h i + 1 + d = Q.d+1
  omega

end Certificate
end HaefligerThurston.Localize
