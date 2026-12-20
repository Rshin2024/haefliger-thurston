import FiniteDirect.RelationsPlot
import FiniteDirect.RelationsEnd
import FiniteDirect.RelationsValid

/-!
# Pullback along all smooth plots of the compact parameter space

The same motion is used on every plot, including plots with repeated
vertices. All marked face identities hold for every compatible choice of
representatives in the quotient of transverse germs.
-/
noncomputable section
namespace FiniteDirect.Recovery.Relations

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box

variable [FiniteDirect.Regularity] {J ι : Type} [Fintype J] [Fintype ι]
    {n m k : ℕ} {B : Board J ι k}
    {u : Family ι n k} {d : FramedCover n m (X B)} {b : Buffer d} {D : Registry b}

def record {S : Relations.Sheet B u D} {T : Motion n B}
    (hT : ∀ x, S.LocalMotion x T) : Assign B u where
  app f hf := ofData (center n) (data T f) (plot_valid hT hf)
  natural f hf w g hg he := by
    rw [pull_ofData]
    have eq : restrictData w (data T f) = data T g := by
      funext a b z
      change T (f (stdSimplex.map w a),f (stdSimplex.map w b),z) = T (g a,g b,z)
      rw [he,he]
    exact ofData_eq.mpr (show EqOn (center n) _ _ from by rw [eq]; exact EqOn.refl _ _)
  endpoint c i h := end_cell hT c i (plot_valid hT h)

theorem assignment (S : Relations.Sheet B u D) : Nonempty (Assign B u) := by
  obtain ⟨T,hT⟩ := S.glue
  exact ⟨record hT⟩

end FiniteDirect.Recovery.Relations
