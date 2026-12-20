import Orbit.GBase
import FiniteDirect.StripHomology

/-! # Forgetting joint regularity and evaluating relative vertex permutations -/
noncomputable section
namespace HTOrbit.G

open FiniteOrderTools Critical.Component

/-- Changing the based vertex after restriction cancels by transport composition. -/
def toPlots (d : Shape) : Strip.Map (joint d) (plots d) where
  app := forget (d := d)
  natural {j k} v t := by
    let _ := reg d
    change forget (FiniteTransport.take v t) = (forget t).pull v
    apply Plot.ext
    intro s
    apply Equiv.ext
    intro x
    exact ((show J d k from t).property.composition
      (stdSimplex.map v (vert 0)) (vert 0) (stdSimplex.map v s) x).symm

variable {d : Shape}

theorem ratio_pull {j k} (p : P d k) (v : Fin (j+1) → Fin (k+1)) (a b : Fin (j+1)) :
    ratio (p.pull v) a b = ratio p (v a) (v b) := by
  simp [ratio, Plot.pull, Plot.normalize, vert, stdSimplex.map_vertex, mul_assoc]

theorem ratio_chain {k} (p : P d k) (a b c : Fin (k+1)) :
    ratio p a b * ratio p b c = ratio p a c := by
  simp [ratio, mul_assoc]

end HTOrbit.G
