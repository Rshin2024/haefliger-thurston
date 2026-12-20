import FourierSlotPair
/-!
# Uniform thresholds for all compressed charts, reserved labels and joint derivative orders
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open Graph Graph.Color
variable {N j : ℕ} {σ : Localize.Label ι N} {R : Gauge.Rates}

def price (ι : Type) [Fintype ι] (N : ℕ) (A : ℕ→ℝ) :=
  Localize.bound (fun v : ι→Cuts N => Sheet.charge (Graph.center N ∘ v)
    (Color.half_pos N) (half_small N) A)

lemma price_nn (ι : Type) [Fintype ι] (N : ℕ) (A : ℕ→ℝ) (r : ℕ) :
    0≤price ι N A r := Localize.bound_pos _ _

lemma price_le (σ : Localize.Label ι N) (A : ℕ→ℝ) :
    Sheet.charge (first σ) (Color.half_pos N) (half_small N) A ≤ price ι N A :=
  Localize.below (fun v : ι→Cuts N => Sheet.charge (Graph.center N ∘ v)
    (Color.half_pos N) (half_small N) A) σ.first

def allowance (ι : Type) [Fintype ι] (N : ℕ) (A : ℕ→ℝ) :=
  min (band N/8 / (A 1+1)) ((1/2)/(price ι N A 1+1))

lemma positive (ι : Type) [Fintype ι] (N : ℕ) (ha : ∀ r, 0≤A r) :
    0<allowance ι N A := by
  have := ha 1
  have := (spaced N).pos
  have := price_nn ι N A 1
  unfold allowance;positivity

lemma permits (ha : ∀ r, 0≤A r) (hd : 0≤d) (e : d≤allowance ι N A) :
    d*A 1≤band N/8 ∧ d*price ι N A 1≤1/2 := by
  obtain ⟨h,t⟩ := le_min_iff.mp e
  have a := ha 1
  have b := price_nn ι N A 1
  exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd).trans
      ((le_div_iff₀ (by positivity : 0<A 1+1)).mp h),
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd).trans
      ((le_div_iff₀ (by positivity : 0<price ι N A 1+1)).mp t)⟩

structure Chart (ι : Type) [Fintype ι] (N b : ℕ) where
  label : Localize.Label ι N
  cuts : label.Protected Set.univ
  axis : Axis ι
  line : axis.vector∈label.directions
  step : ℕ
  depth : step≤b

namespace Chart
variable {K : Chart ι N b} {P : Palette ι (Set ι) (Fin (n+1))}

def Mem (K : Chart ι N b) (d : ℝ) (A : ℕ→ℝ) (P : Palette ι (Set ι) (Fin (n+1))) :=
  Color.Good (Localize.protect K.label.walls (Localize.tolerance N b) K.step) d A P

abbrev Actual (K : Chart ι N b) (d : ℝ) (A : ℕ→ℝ) (P : Palette ι (Set ι) (Fin (n+1))) :=
  Wrapped (first K.label) Sheet.color d (price ι N A) P

theorem realize [Nonempty ι] (u : K.Mem d A P) (ha : ∀ r, 0≤A r)
    (hd : 0≤d) (e : d≤allowance ι N A) :
    Nonempty (K.Actual d A P) := by
  have hp := (permits ha hd e).1
  obtain ⟨v⟩ := Color.Good.unwrap u (covers K.cuts K.depth)
    (by linarith [(spaced N).small] : d*A 1≤1/4) (Color.half_pos N) (half_small N) Sheet.color
  exact ⟨v.perm,v.spec,v.smooth,v.ext.mono hd (price_le K.label A)⟩

lemma of_gate {D : Localize.Gate ι N b} (k : K.step≤b) (h : Color.Fits D j K.step K.label P) :
    K.Mem (D.bound j K.step) (D.high b) P :=
  Color.Good.weaken h Set.Subset.rfl (D.pos _) le_rfl (Localize.envelope_mono k)
    (Localize.positive ι D.rates N b)

end Chart

end HaefligerThurston.Fourier.Slot
