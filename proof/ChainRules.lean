import ChainGate
import FourierGraphTransfers

/-! One-step rules for marked pairs, with a budget slot spent for
each operation, including a possible move to the next time level. -/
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

namespace Gate
variable (D : Gate ι p t) {U V : Markers ι p}

lemma down (h : k<t) (e : D.good k j V (n+1) z) (q : n≤p+2) :
    Terms (D.good (k+1) j V n) (n+2) (Diagram.face _ z) := by
  apply (Localize.down e (D.ok j h.le)).relax
  intro x hx
  exact marked_weaken hx (protect_mono (tolerance_pos ..).le Set.Subset.rfl (Nat.le_succ _))
    (D.pos _) (D.wider (Nat.le_succ _) (by omega)) (faces q) (positive ι D.rates p _)

lemma start_zero (e : D.good k j V 0 z) : Diagram.face _ z = 0 := by
  rw [zero_marked e,map_zero]

variable [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
lemma action (h : k<t) (f : D.moves j S n y) (u : D.good k j V m z)
    (v : U ⊆ V) (w : a≤j+1) (q : n+m≤p+2) :
    Terms (D.good (k+1) a U (n+m)) (2^(p+2))
      ((Diagram.vertical (Graph.act ι)).act y z) := by
  have g := Actor.resize f (D.anti (Nat.sub_le j k))
  have b := act_marked g u (D.ok _ h.le) (spend v)
  apply (b.enlarge ((Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) q))).relax
  intro x hx
  exact marked_weaken hx Set.Subset.rfl (D.pos _) (D.wider (Nat.le_succ _) (by omega))
    (acts q) (positive ι D.rates p _)

local instance nonemptyCuts (p : ℕ) : Nonempty (Cuts p) := ⟨primary p⟩

def division (j : ι) : Cut.Division (Diagram.vertical (Graph.act ι)) (Cuts p) :=
  Cut.spatial (Diagram.Grid.actual ι) Diagram.Grid.injects ((spaced p).selectors j) (primary p)

omit [DecidableEq ι] in
lemma prism (h : k<t) (i : ι) (e : D.good k j V n z) (q : n≤p+1) :
    Terms (D.good (k+1) j V (n+1)) (2^n * Selectors.cost (Cuts p) (n+1))
      ((division (p:=p) i).H z) := by
  have u := (D.prepared j k).allowed k h.le i n (by omega) (n+1) (by omega)
  apply (Graph.prism ((spaced p).selectors i) ((spaced p).valid i) u e).relax
  intro x hx
  exact marked_weaken hx (protect_mono (tolerance_pos ..).le Set.Subset.rfl (Nat.le_succ _))
    (D.pos _) (D.wider (Nat.le_succ _) (by omega))
    (grids i (by omega) (by omega)) (positive ι D.rates p _)

omit [DecidableEq ι] in
lemma insert (h : k<t) (i : ι) (b : Cuts p) (l : List (Cuts p))
    (e : D.good k j (V ∪ assign i l) n z) (q : n≤p+1) :
    Terms (D.good (k+1) j (V ∪ assign i (b::l)) n) (2^n * Selectors.width (Cuts p) n)
      ((division (p:=p) i).S b z) := by
  have u := (D.prepared j k).allowed k h.le i n (by omega) n (by omega)
  have c : n < Fintype.card (Cuts p) := lt_trans (by omega) (count_ge p)
  apply (Graph.slice ((spaced p).selectors i) ((spaced p).valid i) c (primary p) b u e).relax
  intro x hx
  exact marked_weaken hx (add_cut _ _ _ _ (tolerance_pos ..).le) (D.pos _)
    (D.wider (Nat.le_succ _) (by omega)) (grids i (by omega) (by omega)) (positive ι D.rates p _)

end Gate
end HaefligerThurston.Localize
