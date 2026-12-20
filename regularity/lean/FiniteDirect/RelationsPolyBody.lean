import FiniteDirect.RelationsPolyBodyCore
import FiniteDirect.RelationsPolyDetect

/-! # Continuous evaluation on the compact polynomial body -/
noncomputable section
namespace FiniteDirect.Recovery.Relations.Poly
open FiniteTransport

/-- A finite family of singular simplices pastes continuously over its
polynomial body. The target space needs no separation hypothesis. -/
theorem paste {A Y : Type} [Fintype A] [TopologicalSpace Y] {q : ℕ}
    (g : A → C(Δ q,Y)) :
    IsCompact (body g) ∧ ∃ F : C(↥(body g),Y),
      ∀ a (x : Δ q), F ⟨marks g (g a) x.val,body_mem g a x⟩ = g a x :=
  paste_of_detection g (detects g)

end FiniteDirect.Recovery.Relations.Poly
