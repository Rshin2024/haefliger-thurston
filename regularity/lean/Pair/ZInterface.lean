import Pair.MxInterface

/-! Longitudinality of the tensor defined by continuous empirical tests. -/
noncomputable section
namespace HTPair
open MeasureTheory Filter
open scoped Topology

def ZLaw (d : Shape) : Prop :=
  ∀ {x : E d} {r β amp L : ℝ} (W : WAnalytic x r β amp L)
    {G : Type} [Group G] {a : G →* Maps d} {R : ℝ}
    (P : Marked d G a W.N W.G R),
    1 ≤ L → (∀ g, uniformD (a g)) → ∀ (g : G) (i : Fin d.p) (b : G)
    (V : P.Y × Freq d → Tensor d),
    (∀ j, MemLp (fun y => V y j) 2 (P.μ.prod (law d))) →
    (∀ j (w : C(P.Y × Freq d,ℝ)),
      Tendsto (fun m => ∫ t, form (a g m) t j *
        (W.G m).read (W.z m) i (a b m) (fun k z q => w (P.marks m k z,q)) t)
      (hyperfilter ℕ).toFilter (𝓝 (∫ y, V y j * w y ∂P.μ.prod (law d)))) →
    ∀ᵐ y ∂P.μ.prod (law d), Longitudinal (trans (P.A b y.1) y.2.val) (V y)

end HTPair
