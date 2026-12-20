import FourierSlotFaces
import FourierLightShift
/-!
# All fixed shifts and root losses at a shared witness of actual Fourier rows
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
open ThinArray ThinArray.Slit
variable {I : Type} {N : ℕ} {K : I→Chart ι N b}
    {a : Weight I} {W : Witness a} {s : I→ℝ}
    {P Q : I→Palette ι (Set ι) (Fin (n+1))}


open Tower

lemma Size.high {R : Gauge.Rates} (D : I→Localize.Gate ι N b)
    (j : I→ℕ)
    (he : ∀ i, (D i).scale 0 ≤ allowance ι N (Localize.envelope ι R N b))
    (hr : Assembly.Rates.Rapid W.val (fun i => (D i).bound (j i) (K i).step)) :
    Size W N (Localize.envelope ι R N b) (fun i => (D i).bound (j i) (K i).step) ι :=
  ⟨Localize.positive _ _ _ _,fun i => (D i).pos _,
    fun i => ((D i).anti (Nat.zero_le _)).trans (he i),hr⟩

theorem charted [Nonempty ι] {R : Gauge.Rates} (D : I→Localize.Gate ι N b)
    (h : ∀ i, (D i).rates=R) (j : I→ℕ)
    (he : ∀ i, (D i).scale 0 ≤ allowance ι N (Localize.envelope ι R N b))
    (hr : Assembly.Rates.Rapid W.val (fun i => (D i).bound (j i) (K i).step))
    (f : ∀ i, Color.Fits (D i) (j i) (K i).step (K i).label (P i)) :
    Nonempty (Reading W (fun i => (D i).bound (j i) (K i).step)
      (Localize.envelope ι R N b) K P) := by
  apply reading _ (Size.high D j he hr)
  intro i
  rw [←h i]
  exact Chart.of_gate (K i).depth (f i)

variable [DecidableEq ι] [Nonempty ι] {J : Type} {q : I→Row J}
    {c : Bootstrap.Parameters} {plan : Round.Plan ι c} {τ : Trace plan J}

lemma shifted (h : Assembly.Rates.Dominates (τ.family.T ∘ q) W.val) {r : I→ℕ}
    (e : ∀ i, (q i).2≤r i+k) (l : ℕ) (hl : l≠0) :
    Assembly.Rates.Rapid W.val
      (fun i => (Gauge.shrink τ ((q i).1,r i)) ^ ((l:ℝ)⁻¹)) := by
  have w := Light.earlier (v:=fun i => ((q i).1,r i)) h (fun _ => rfl) e
  exact Rapid.rapid_root (Light.rapid w 0) (fun i => (Gauge.shrink_pos _ _).le) hl

lemma witness (L : Levels τ.family) (j : ℕ)
    (e : ∀ i, W.val i ≤ L.weight.val (q i)) (m : ℕ) (hm : m≠0)
    (h : Tendsto q cofinite cofinite) :
    Assembly.Rates.Rapid W.val
      (fun i => (Gauge.shrink τ ((q i).1,(q i).2-(K i).step-j)) ^ ((m:ℝ)⁻¹)) := by
  have a : Assembly.Rates.Dominates (τ.family.T ∘ q) W.val := by
    intro M hM
    filter_upwards [h.eventually (L.dominated M hM)] with i hi
    exact (mul_le_mul_of_nonneg_left (e i) hM.le).trans hi
  apply shifted (k:=b+j) a _ _ hm
  intro i
  have u := (K i).depth;omega


end HaefligerThurston.Fourier.Slot
