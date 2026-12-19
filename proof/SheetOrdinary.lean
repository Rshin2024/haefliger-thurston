import SheetScreen

/-! All coordinate cuts and sheets on an arbitrary smooth cycle
in the full degree range. Costs refer to the same launch. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Localize
open Smooth Fourier Fourier.Tower Fourier.Tower.Round Wall
open Refinement Refinement.Tuples Finsupp Telescope
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n m k p t a r : ℕ} {b : Bootstrap.Parameters} {Q : Plan ι b} {τ : Trace Q J} {ν : J}
    {D : Gate ι Q.d t} {V : Set (Space ι)}

open Filter AffinePlot AffinePlot.Stairs

theorem ordinary (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (p : ℕ)
    (h : p+1 ≤ Fintype.card ι) :
    ∃ (v : Pass.Solution (Prefix.Phase.standard ι)) (A : ℝ), v.plan.d=p+1 ∧
      ∀ x : Chain (Space ι) (p+1), differential p x = 0 →
      ∀ t, required ι v.plan.d ≤ t → ∀ ε : ℝ, 0 < ε →
      ∃ R : Gauge.Rates, R.small ≤ ε ∧ ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop,
        ∃ e : Light.Result v x A v.plan.d t j R d,
          furnished e.input.entry.trace () e.prepared.gate e.input.origin.x e.input.origin.m := by
  obtain ⟨v,A,g,z⟩ := Light.ordinary_screen ι p h
  refine ⟨v,A,g,?_⟩
  intro x hx t ht ε he
  obtain ⟨R,hR,f⟩ := z x hx t ((enough ..).trans ht) ε he
  refine ⟨R,hR,fun d w => ?_⟩
  filter_upwards [f d w] with j u
  obtain ⟨e,h₁,h₂,h₃⟩ := u
  exact ⟨e,available (by omega) ht h₁ h₂ h₃⟩

theorem prices (τ : Trace Q J) (L : Levels τ.family) {m : J → ℕ}
    (e : Priced L (fun i _ => m i)) :
    Priced L (fun i => finalPrice ι Q.d (actions ι Q.d) (m i)
      (rowCost Q.d (totalPrice τ i) (Fintype.card ι))
      (width Q.d (m i) (totalPrice τ i) (Fintype.card ι))) :=
  ((Priced.total L).widths e _ _).sheets_fee ((Priced.total L).rows _ _) e _ _

end HaefligerThurston.Sheets
