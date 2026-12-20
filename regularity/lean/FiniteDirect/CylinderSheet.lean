import FiniteDirect.CylinderSheetCutoff
import FiniteDirect.CylinderBranch

/-! One parameter sheet recovering both independent systems of boundary
charts, with an invertible vertical derivative along the cylinder. -/

namespace FiniteDirect.Recovery.Cylinder
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front

variable [FiniteDirect.Regularity] {n m k : ℕ}
    {u : Family n k} {d : FramedCover n m (X k)} {b : Buffer d}

theorem relative_sheet (t : Lift u d b) (D : Registry b) : Nonempty (Sheet u D) := by
  obtain ⟨A,hA,hp,hb,F,hF,allowed,good,he⟩ := relative_map t D
  exact ⟨⟨F,hF,allowed,good,read_of_mixture t D A hA.continuous hp hb F he⟩⟩

end FiniteDirect.Recovery.Cylinder
