import Peak.WObs
import Peak.WSInterface
import Peak.LInterface

/-! Target statement for a pair of probes assigned to one representative. -/
noncomputable section
namespace Peak.Q
open Metric MeasureTheory Filter
open scoped Topology
variable {d : Shape} {n : ℕ}


def Tied (d : Shape) : Prop :=
  ∀ {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)} {x : E d} {r β a L : ℝ}
    {Ω : ℕ → Type} [∀ m, Fintype (Ω m)] [∀ m, Nonempty (Ω m)]
    {u : ∀ m, Fin (N m) → Ω m → Tone d} {C η : ℕ → ℝ},
    (∀ m, GridData x r β a L (G m)) → 0 < a → 1 ≤ L → Tendsto N atTop atTop →
    (∀ m, ToneLaw (N m) (C m) (η m) (u m)) →
  ∀ {ι : Type} [Fintype ι] {A : ι → Maps d} {μ : ℝ}, (∀ j, uniformD (A j)) →
  ∀ (P : Masks A N G μ) (i : Fin d.p) (l : P.L) (s t : ι),
    P.rep l s = P.rep l t →
    Tendsto (fun m =>
      (∫ y, (G m).meanGram (u m) i i (A s m)⁻¹ (A s m)⁻¹ (P.w l m) (P.w l m) y) -
      2 * (∫ y, (G m).meanGram (u m) i i (A s m)⁻¹ (A t m)⁻¹ (P.w l m) (P.w l m) y) +
      (∫ y, (G m).meanGram (u m) i i (A t m)⁻¹ (A t m)⁻¹ (P.w l m) (P.w l m) y))
      atTop (𝓝 0)

end Peak.Q
