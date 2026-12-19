import AdjustLaunch

/-! Uniform bounds across all occupied edge coefficients. Only
finite sets at any bounded collection of time levels are used. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι I J X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d δ ε : ℝ} {D D' : Gate ι p t} {R : Gauge.Rates}
    {S : Set (Space ι)} {g : Point n → AffinePlot.Sheets.Lifts ι}
    {F : Gauge.Plots ι X} {v : Fin (n+1) → X} {l : List ι}
    {y : Bundle ι}
open Wall Paths Finsupp
variable {Q : DiagramFilling (Sheets.W ι) p}
    {C : Localize.Control D Q} {J₀ : Q.Index → List ι}
    {f : ℕ → ℕ} {b a : ℕ} {i : Q.Index}

open Filter
open scoped Topology

def upper (Q : DiagramFilling (Sheets.W ι) p) :=
  {i : Q.Index | coeff Q i ≠ 0 ∧ Q.h i=p}

lemma stages (Q : DiagramFilling (Sheets.W ι) p) :
    Tendsto (fun i : ↥(upper Q) => Q.stage i.val) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro n
  apply eventually_cofinite.mpr
  have u := Q.fill.stable.local_finite n
  apply (u.preimage (f:=fun i : ↥(upper Q) => i.val) Subtype.val_injective.injOn).subset
  intro i hi
  exact ⟨Nat.lt_of_not_ge hi,i.property.1⟩

def sizeAt (D : Gate ι p t) (k j : ℕ) := root (D.bound j (k+1))

lemma cap (D : Gate ι p t) (k j : ℕ) :
    sizeAt D k j ≤ root (D.scale 0) := root_mono (D.pos _) (D.anti (Nat.zero_le _))

lemma scale_tends (Q : DiagramFilling (Sheets.W ι) p) (k : ℕ)
    (e : Tendsto D.scale atTop (𝓝 0)) :
    Tendsto (fun i : ↥(upper Q) => sizeAt D k (Q.stage i.val)) cofinite (𝓝 0) := by
  have t : Tendsto (fun i : ↥(upper Q) => Q.stage i.val - (k+1)) cofinite atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [((stages Q).eventually_ge_atTop (n+(k+1)))] with i hi
    omega
  exact tends.comp (e.comp t)

def area (C : Localize.Control D Q) (i : Q.Index) (k : ℕ) :=
  protect (C.label i).walls (tolerance p t) (k+3)

def allowance (C : Localize.Control D Q) (J₀ : Q.Index → List ι)
    (k a : ℕ) (f : ℕ→ℕ) (B : ℕ→ℝ) :=
  ∀ i ∈ upper Q,
    Triangle.Fills (area C i k) (sizeAt D k (Q.stage i)) B
      (Triangle.tariff (f (Q.stage i+1)) a) (J₀ i) (coeff Q i)

end HaefligerThurston.Sheets.Adjust
