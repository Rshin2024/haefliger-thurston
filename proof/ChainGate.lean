import ChainCollars

/-! A decreasing sequence of allowed variations and one common
low-order bound on every actor of a diagram. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Diagram.Grid Smooth AffinePlot AffinePlot.Sheets Rapid
open Wall Refinement Refinement.Tuples
open scoped Diagram Classical ContDiff
variable {ι I J X Y : Type} [Fintype ι] {n m k a r : ℕ} {c d ε : ℝ}
    {S : Set (Space ι)} {R : Gauge.Rates} {F : Gauge.Plots ι X}
    {g : Point n → Lifts ι} {v : Fin (n+1) → X} {A B : ℕ → ℝ}
    {y : Gauge.Tag ι} {z : Graph.Chains ι}

variable {p t j q : ℕ}
open scoped BigOperators

structure Gate (ι : Type) [Fintype ι] (p t : ℕ) where
  rates : Gauge.Rates
  tight : rates.small ≤ tolerance p t
  scale : ℕ → ℝ
  pos : ∀ n, 0 ≤ scale n
  anti : Antitone scale
  small : ReadyAt ι rates p t (scale 0)

namespace Gate
variable (D : Gate ι p t) {U V : Markers ι p}

def bound (j k : ℕ) := D.scale (j-k)
def high (k : ℕ) := envelope ι D.rates p k

def good (k : ℕ) (j : ℕ) (V : Markers ι p) (m : ℕ) :=
  Marked (protect V (tolerance p t) k) (D.bound j k) (D.high k) m

def moves (j : ℕ) (S : Set (Space ι)) :=
  Actor (tolerance p t) D.rates S (D.scale j)

lemma prepared (j k : ℕ) : ReadyAt ι D.rates p t (D.bound j k) :=
  D.small.lower (D.anti (Nat.zero_le _)) (D.pos _)

lemma ok (j : ℕ) (e : k≤t) : Suitable (D.bound j k) (D.high k) :=
  (D.prepared j k).small k e

lemma wider (_e : k≤r) (b : a+k ≤ j+r) :
    D.bound j k ≤ D.bound a r := D.anti (by omega)

lemma less (u : U ⊆ V) (e : k≤r) (b : a+k ≤ j+r) (w : D.good k j V n z) :
    D.good r a U n z :=
  marked_weaken w (protect_mono (tolerance_pos ..).le u e) (D.pos _)
    (D.wider e b) (envelope_mono e) (positive ι D.rates p r)

lemma starts (e : n≤p+2) (a : m≤j+k) (w : Actor (tolerance p t) D.rates S (D.scale j) n y)
    (g : 0<n) : D.good k m ∅ n (Diagram.orbit _ y) := by
  have u : protect (∅ : Markers ι p) (tolerance p t) k = ∅ := by ext;simp [protect]
  apply marked_weaken (start_mark w g (D.pos _)) (le_of_eq u) (D.pos _)
    (D.anti (show m-k≤j by omega)) _ (positive ι D.rates p k)
  exact (Localize.starts e).trans (envelope_mono (Nat.zero_le _))

lemma tolerance_le (p t : ℕ) : tolerance p t ≤ 1/8 :=
  (div_le_self (spaced p).pos.le (by linarith [Nat.cast_nonneg (α:=ℝ) t])).trans
    (spaced p).small

variable [DecidableEq ι] [Nonempty ι]
lemma unit (j : ℕ) (S : Set (Space ι)) : D.moves j S 0 1 := by
  let γ : Gauge.Setup ι :=
    ⟨0,S,D.rates,by rw [Gauge.threshold,pow_zero,div_one];exact D.tight.trans (tolerance_le ..),
      D.scale j,D.pos _,(D.ok j (Nat.zero_le t)).unit⟩
  exact certify (γ:=γ) (k:=0) le_rfl D.tight (γ.control.unit _) (l:=[()]) rfl

end Gate
end HaefligerThurston.Localize
