import FiniteDirect.CylinderValidCore
import FiniteDirect.CylinderRead

/-! # Validity of every ambient Cʳ plot of the recovered cylinder -/

noncomputable section
namespace FiniteDirect.Recovery.Cylinder

open FiniteOrderTools FiniteGerms FiniteGerms.Front
open FiniteTransport

variable [FiniteDirect.Regularity] {n m k j : ℕ}

/-- A single locally defined motion induces a valid transverse germ over
every simplex plot. The exterior condition for the center is empty. -/
theorem plot_valid {u : Family n k} {d : FramedCover n m (X k)}
    {b : Buffer d} {D : Registry b} {S : Cylinder.Sheet u D} {T : Motion n k}
    (hT : ∀ x, S.LocalMotion x T) {f : C(Δ j,X k)} (hf : Smooth f) :
    Box.Valid (center n) (data T f) := by
  refine ⟨?_, fun _ _ he => False.elim he⟩
  intro a z hz
  have hzero : z = 0 := Set.mem_singleton_iff.mp hz
  subst z
  obtain ⟨i,hi⟩ := Sheet.active_index b (f a)
  exact chart_of_plot_view hf a (S.view_smooth (f a) i) (S.view_unit hi)
    (hT (f a)).tends ((hT (f a)).reads i hi)

end FiniteDirect.Recovery.Cylinder
