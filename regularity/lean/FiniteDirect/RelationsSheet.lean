import FiniteDirect.RelationsSheetCutoff
import FiniteDirect.RelationsBranch

/-! One parameter sheet recovering all the independent systems of boundary
charts, with an invertible vertical derivative along the board. -/

namespace FiniteDirect.Recovery.Relations
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front

variable [FiniteDirect.Regularity] {J ι : Type} [Fintype J] [Fintype ι] {n m k : ℕ}
    {B : Board J ι k}
    {u : Family ι n k} {d : FramedCover n m (X B)} {b : Buffer d}

theorem relative_sheet (t : Lift B u d b) (D : Registry b) : Nonempty (Relations.Sheet B u D) := by
  obtain ⟨A,hA,hp,hb,F,hF,allowed,good,he⟩ := relative_map t D
  exact ⟨⟨F,hF,allowed,good,read_of_mixture t D A hA.continuous hp hb F he⟩⟩

end FiniteDirect.Recovery.Relations
