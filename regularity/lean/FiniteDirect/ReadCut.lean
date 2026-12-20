import FiniteDirect.Order
import FiniteDirect.ReadCutCone
import FiniteDirect.LiftFrame

/-!
# Finite extraction from a map to the framed Haefliger space

A continuous map from a compact metric space to the actual pointed
path-space fiber can be deformed to the realization of a finite atlas.
No basepoint constraint is placed on the map or the homotopy.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms

theorem extract {X : Type} [MetricSpace X] [CompactSpace X] {n : ℕ}
    (f : C(X,Framed n)) :
    ∃ m, ∃ d : FramedCover n m X, f.Homotopic d.realize := by
  obtain ⟨F,hM,h⟩ := can_frame f
  exact extract_from_frame f F hM h

end FiniteOrderTools.FiniteGerms
