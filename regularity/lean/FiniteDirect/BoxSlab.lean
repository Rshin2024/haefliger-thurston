import FiniteDirect.Order
import FiniteDirect.BoxBrick

/-!
# A rectangle with prescribed horizontal walls

The active coordinate of a slab is r. Its two ends may be marked
independently. The passive walls depend only on the other coordinates.
Additional marked levels are encoded by a finite set of real numbers.
-/
noncomputable section
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open Set

structure Slab (n : ℕ) where
  l : Fin n → ℝ
  u : Fin n → ℝ
  lt : ∀ j, l j < u j
  r : Fin n
  walls : Finset (Fin n)
  free : r ∉ walls

namespace Slab

def side (D : Slab n) (x : E n) : Prop :=
  ∃ j ∈ D.walls, x j = D.l j ∨ x j = D.u j

def body (D : Slab n) (a b : ℝ) : Set (E n) :=
  {x | (∀ j, j ≠ D.r → D.l j ≤ x j ∧ x j ≤ D.u j) ∧ a ≤ x D.r ∧ x D.r ≤ b}

def region (D : Slab n) (a b : ℝ) (low high : Prop) (T : Finset ℝ) : Region n :=
  ⟨D.body a b, {x | x ∈ D.body a b ∧
    (D.side x ∨ (low ∧ x D.r = a) ∨ (high ∧ x D.r = b) ∨ x D.r ∈ T)}⟩

lemma body_eq (D : Slab n) (a b : ℝ) :
    D.body a b = brick (Function.update D.l D.r a) (Function.update D.u D.r b) := by
  ext x
  constructor
  · rintro ⟨h,hx⟩ j
    by_cases hj : j = D.r
    · simpa only [hj,Function.update_self] using hx
    · simpa only [Function.update_of_ne hj] using h j hj
  · intro h
    exact ⟨fun j hj => by simpa only [Function.update_of_ne hj] using h j,
      by simpa only [Function.update_self] using h D.r⟩

lemma compact (D : Slab n) (a b : ℝ) : IsCompact (D.body a b) := by
  rw [D.body_eq]
  exact brick_compact _ _

end Slab

end FiniteTransport.Box
