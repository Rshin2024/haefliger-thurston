import Range.Address

/-! # Canonical anchor, bounded shapes and face arrows -/
noncomputable section
namespace HTRange

variable {p B k : ℕ}

def anchor (B : ℕ) (V : Fin (k+1) → Addr p) : Addr p :=
  let m := Finset.univ.inf' Finset.univ_nonempty (fun v => (V v).1)
  (m, fun i => Finset.univ.inf' Finset.univ_nonempty
      (fun v => (V v).2 i / B^((V v).1 - m)))

def normalize (B : ℕ) (V : Fin (k+1) → Addr p) (v : Fin (k+1)) : Addr p :=
  let a := anchor B V
  ((V v).1 - a.1, fun i => (V v).2 i - B^((V v).1 - a.1) * a.2 i)

structure Shape (p B : ℕ) where
  dim : ℕ
  le : dim ≤ p + 1
  V : Fin (dim + 1) → Addr p
  normal : anchor B V = 0
  tag : ∀ v, (V v).1 ≤ 1
  offset : ∀ v i, (V v).2 i ≤ B

def Shape.slots (s : Shape p B) : Set (Addr p) :=
  {a | Legal B a ∧ ∀ v, Legal B (join B a (s.V v))}

structure Arrow (s t : Shape p B) where
  pos : Fin (t.dim+1) ↪o Fin (s.dim+1)
  w : Addr p
  eqn : ∀ v, s.V (pos v) = join B w (t.V v)

def Arrow.map {s t : Shape p B} (f : Arrow s t) (a : Addr p) : Addr p :=
  join B a f.w

abbrev Cell (p B k : ℕ) := {s : Shape p B // s.dim = k}

end HTRange
