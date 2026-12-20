import FiniteDirect.RelationsValidCore
import FiniteDirect.RelationsRead

/-! # Validity of every ambient Cʳ plot of the recovered compact parameter space -/

noncomputable section
namespace FiniteDirect.Recovery.Relations

open FiniteOrderTools FiniteGerms FiniteGerms.Front
open FiniteTransport

variable [FiniteDirect.Regularity] {J ι : Type} [Fintype J] [Fintype ι]
    {n m k j : ℕ} {B : Board J ι k}

/-- A single locally defined motion induces a valid transverse germ over
every simplex plot. The exterior condition for the center is empty. -/
theorem plot_valid {u : Family ι n k} {d : FramedCover n m (X B)}
    {b : Buffer d} {D : Registry b} {S : Relations.Sheet B u D} {T : Motion n B}
    (hT : ∀ x, S.LocalMotion x T) {f : C(Δ j,X B)} (hf : Smooth f) :
    Box.Valid (center n) (data T f) := by
  refine ⟨?_, fun _ _ he => False.elim he⟩
  intro a z hz
  have hzero : z = 0 := Set.mem_singleton_iff.mp hz
  subst z
  obtain ⟨i,hi⟩ := Sheet.active_index b (f a)
  exact chart_of_plot_view hf a (S.view_smooth (f a) i) (S.view_unit hi)
    (hT (f a)).tends ((hT (f a)).reads i hi)

end FiniteDirect.Recovery.Relations
