import FiniteDirect.TransportStatement
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Natural grid addresses and scalar spatial slots for the strict range -/
noncomputable section
namespace HTRange
open FiniteTransport Metric

abbrev Addr (p : ℕ) := ℕ × (Fin p → ℕ)

variable {p n d B : ℕ}

def Legal (B : ℕ) (a : Addr p) : Prop := ∀ i, a.2 i ≤ B ^ a.1

def InteriorAddr (B : ℕ) (a : Addr p) : Prop := ∀ i, a.2 i < B ^ a.1

def join (B : ℕ) (a w : Addr p) : Addr p :=
  (a.1 + w.1, fun i => B ^ w.1 * a.2 i + w.2 i)

/-- Predicates tested only on legal addresses. -/
inductive Admissible (B : ℕ) : Set (Addr p) → Prop where
  | all : Admissible B Set.univ
  | depth (k : ℕ) : Admissible B {a : Addr p | a.1 = k}
  | low (i : Fin p) (b : ℕ) : Admissible B {a : Addr p | a.2 i = b}
  | high (i : Fin p) (b : ℕ) : Admissible B {a : Addr p | B ^ a.1 - a.2 i = b}
  | res (i : Fin p) (k b : ℕ) : Admissible B {a : Addr p | a.2 i % B^k = b}
  | compl {S : Set (Addr p)} : Admissible B S → Admissible B Sᶜ
  | inter {S T : Set (Addr p)} : Admissible B S → Admissible B T → Admissible B (S ∩ T)
  | union {S T : Set (Addr p)} : Admissible B S → Admissible B T → Admissible B (S ∪ T)
  | congr {S T : Set (Addr p)} : Admissible B S →
      (∀ a, Legal B a → (a ∈ S ↔ a ∈ T)) → Admissible B T

structure Grid (p n d B : ℕ) where
  q : ℝ
  pos : 0 < q
  small : q < 1
  rate : (B : ℝ) * q^d = 2
  center : Addr p → E n

namespace Grid

def rad (g : Grid p n d B) (a : Addr p) := g.q^(a.1+1)
def chart (g : Grid p n d B) (a : Addr p) (y : E n) := g.center a + g.rad a • y
def slot (g : Grid p n d B) (a : Addr p) := closedBall (g.center a) (g.rad a)
def K (g : Grid p n d B) (S : Set (Addr p)) := closure (⋃ a ∈ S, g.slot a)

end Grid
end HTRange
