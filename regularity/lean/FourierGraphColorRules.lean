import FourierGraphColorGate
/-!
# One budget step per vertical face, normalization or actor shuffle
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


theorem Saved.down (h : Saved D k j U (n+1) z) (u : k<b) (p : n≤N+2) :
    Terms (Saved D (k+1) j U n) (n+2) (Diagram.face _ z) := by
  apply (Single.face (enough (D.ok _ u.le)) h).relax
  intro x hx
  exact hx.weaken (protect_mono (tolerance_pos ..).le Set.Subset.rfl (Nat.le_succ _))
    (D.pos _) (D.wider (Nat.le_succ _) (by omega)) (Localize.faces p)
    (Localize.positive ι D.rates N _)

theorem Kept.down (h : Kept D k j U L (n+1) z) (u : k<b) (p : n≤N+2) :
    Terms (Kept D (k+1) j U L n) (n+2) (Diagram.face _ z) := by
  apply (Marked.face (enough (D.ok _ u.le)) h).relax
  intro x hx
  exact hx.weaken (protect_mono (tolerance_pos ..).le Set.Subset.rfl (Nat.le_succ _))
    (protect_mono (tolerance_pos ..).le Set.Subset.rfl (Nat.le_succ _))
    (D.pos _) (D.wider (Nat.le_succ _) (by omega)) (Localize.faces p)
    (Localize.positive ι D.rates N _)

def pallet (D : Localize.Gate ι N b) (k j : ℕ) (U : Markers ι N) :=
  Source.member (protect U (tolerance N b) k) (D.bound j k) (D.high k) (κ:=κ)

theorem unpack (h : Terms (Saved D k j U n) r z) (u : k<b) (p : n≤N+2) :
    Terms (pallet D (k+1) j U n) (r*2^n) (Source.unpack ι κ z) := by
  apply (Source.list h (enough (D.ok _ u.le))).relax
  rintro _ ⟨F,t,e,rfl⟩
  exact ⟨F,t.weaken (protect_mono (tolerance_pos ..).le Set.Subset.rfl (Nat.le_succ _))
    (D.pos _) (D.wider (Nat.le_succ _) (by omega)) (Localize.faces p)
    (Localize.positive ι D.rates N _),e,rfl⟩

variable [DecidableEq ι]

theorem Saved.action (h : Saved D k j U n z) (u : k<b) (f : D.moves j S m q)
    (v : H'⊆U) (w : a≤j+1) (p : m+n≤N+2) :
    Terms (Saved D (k+1) a H' (m+n)) (2^(N+2))
      ((Diagram.diagonal (act ι) κ).left.act q z) := by
  have e := Localize.Actor.resize f (D.anti (Nat.sub_le j k))
  have t := Single.act (from_actor e) (enough (D.ok _ u.le)) (allows (spend v)) h
  apply (t.enlarge (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) p)).relax
  intro x hx
  exact hx.weaken Set.Subset.rfl (D.pos _) (D.wider (Nat.le_succ _) (by omega))
    (Localize.acts p) (Localize.positive ι D.rates N _)

theorem Kept.action (h : Kept D k j U L n z) (u : k<b) (f : D.moves j S m q)
    (v : H'⊆U) (r : K⊆L) (w : a≤j+1) (p : m+n≤N+2) :
    Terms (Kept D (k+1) a H' K (m+n)) (2^(N+2))
      ((Diagram.diagonal (act ι) κ).left.act q z) := by
  have e := Localize.Actor.resize f (D.anti (Nat.sub_le j k))
  have t := Marked.act (from_actor e) (enough (D.ok _ u.le))
    (allows (spend v)) (allows (spend r)) h
  apply (t.enlarge (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) p)).relax
  intro x hx
  exact hx.weaken Set.Subset.rfl Set.Subset.rfl (D.pos _)
    (D.wider (Nat.le_succ _) (by omega)) (Localize.acts p)
    (Localize.positive ι D.rates N _)

end Color

end HaefligerThurston.Fourier.Graph
