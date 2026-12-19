import FourierGraphColorScreen
/-!
# Simultaneous spatial bounds on unwrapped lists, independent of labels and stages
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open HaefligerThurston.Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

namespace Color
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Diagram.Grid
open scoped Diagram Classical
variable {κ κ' : Type} {E V W : Set (Ω ι)}

variable {z : Cycle ι κ} {F H : Palette ι κ (Fin (n+1))}

open Localize
variable {N b a : ℕ} {D : Localize.Gate ι N b} {U L H' K : Markers ι N}
    {q : Gauge.Tag ι} {S : Set (Space ι)} {R : Gauge.Rates}

variable {σ η : Localize.Label ι N}


lemma half_pos (N : ℕ) : 0<band N/2 := _root_.half_pos (spaced _).pos
lemma half_small (N : ℕ) : band N/2 ≤ 1/4 := (small_band _).trans (by norm_num)

def options (ι : Type) [Fintype ι] (R : Gauge.Rates) (N b : ℕ)
    (s : (ι→Cuts N) × Fin (b+1) × Fin (N+3)) :=
  Sheet.charge (Graph.center N ∘ s.1) (half_pos N) (half_small N)
    (faceCost (Localize.envelope ι R N s.2.1.val) s.2.2.val)

def charges (ι : Type) [Fintype ι] (R : Gauge.Rates) (N b : ℕ) :=
  Localize.bound (options ι R N b)

lemma charge_nn (ι : Type) [Fintype ι] (R : Gauge.Rates) (N b r : ℕ) :
    0≤charges ι R N b r := Localize.bound_pos _ _

lemma charge_le (σ : Localize.Label ι N) (k' : k≤b) (n' : n≤N+2) :
    Sheet.charge (first σ) (half_pos N) (half_small N) (faceCost (D.high k) n) ≤
      charges ι D.rates N b :=
  Localize.below (options ι D.rates N b)
    (σ.first,⟨k,Nat.lt_succ_of_le k'⟩,⟨n,Nat.lt_succ_of_le n'⟩)

variable [Nonempty ι]

theorem Safe.physical (e : Safe D) (p : σ.Protected Set.univ)
    (k' : k<b) (n' : n≤N+2) {z : Cycle ι (Set ι)}
    (h : Terms (Saved D k j σ.walls n) r z) :
    Terms (Source.plot (D.bound j k) (charges ι D.rates N b) n)
      (r*2^n) (Source.physical (first σ) z) := by
  apply (Source.physical_terms h (enough (D.ok _ k'.le)) (covers p k'.le)
    ((e.pulled j k' n').trans (half_small N)) (half_pos N) (half_small N)).relax
  rintro _ ⟨g,u,a,w,rfl⟩
  exact ⟨g,u,a,w.mono (D.pos _) (charge_le σ k'.le n'),rfl⟩

theorem Safe.wrap (e : Safe D) (p : σ.Protected Set.univ) (k' : k≤b)
    (h : Good (protect σ.walls (tolerance N b) k) (D.bound j k) (D.high k) F)
    (w : (ι→ℤ)→κ) :
    Nonempty (Wrapped (first σ) w (D.bound j k)
      (Sheet.charge (first σ) (half_pos N) (half_small N) (D.high k)) F) :=
  h.unwrap (covers p k') ((e.small j k').trans (half_small N)) (half_pos N) (half_small N) w

end Color

end HaefligerThurston.Fourier.Graph
