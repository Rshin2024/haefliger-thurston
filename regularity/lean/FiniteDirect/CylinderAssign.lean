import FiniteDirect.CylinderPrismData
import FiniteDirect.CylinderEnd
import FiniteDirect.CylinderValid

/-!
# Pullback along all smooth plots of the cylinder

The same motion is used on every plot, including plots with repeated
vertices. The two end identities hold for every compatible choice of
representatives in the quotient of transverse germs.
-/
noncomputable section
namespace FiniteDirect.Recovery.Cylinder

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Family n k} {d : FramedCover n m (X k)} {b : Buffer d} {D : Registry b}

def record {S : Cylinder.Sheet u D} {T : Motion n k}
    (hT : ∀ x, S.LocalMotion x T) : Assign u where
  app f hf := ofData (center n) (data T f) (plot_valid hT hf)
  natural f hf w g hg he := by
    rw [pull_ofData]
    have eq : restrictData w (data T f) = data T g := by
      funext a b z
      change T (f (stdSimplex.map w a),f (stdSimplex.map w b),z) = T (g a,g b,z)
      rw [he,he]
    exact ofData_eq.mpr (show EqOn (center n) _ _ from by rw [eq]; exact EqOn.refl _ _)
  endpoint c i h := end_cell hT c i (plot_valid hT h)

theorem assignment (S : Cylinder.Sheet u D) : Nonempty (Assign u) := by
  obtain ⟨T,hT⟩ := S.glue
  exact ⟨record hT⟩

end FiniteDirect.Recovery.Cylinder
