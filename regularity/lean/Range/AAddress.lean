import Range.Address

/-! # Finite tests for a grid prefix -/
noncomputable section
namespace HTRange.A

variable {p : ℕ}

def tag (B m j x : ℕ) : Fin 3 :=
  if 4 * B * x < B^j then 1 else if 4 * B * (B^m - x) < B^j then 2 else 0

def status (B j : ℕ) (a : Addr p) : Fin p → Fin 3 := fun i => tag B a.1 j (a.2 i)

def Res (B k : ℕ) (a b : Addr p) : Prop :=
  ∀ i, a.2 i % B^k = b.2 i % B^k

def Prefix (B k : ℕ) (a b : Addr p) : Prop :=
  Res B k a b ∧ ∀ j, j < k → status B j a = status B j b

def Grouped (B k : ℕ) (a b : Addr p) : Prop :=
  a = b ∨ k < a.1 ∧ k < b.1 ∧ Prefix B k a b

def Near (B k : ℕ) (a b : Addr p) : Prop :=
  a = b ∨ k < a.1 ∧ k < b.1 ∧ Res B k a b ∧
    (∀ i, min (a.2 i) (B^k) = min (b.2 i) (B^k)) ∧
    (∀ i, min (B^a.1 - a.2 i) (B^k) = min (B^b.1 - b.2 i) (B^k))

def inc (a : Addr p) (i : Fin p) : Addr p :=
  (a.1, Function.update a.2 i (a.2 i + 1))

def up (B : ℕ) (a : Addr p) : Addr p := (a.1 + 1, fun i => B * a.2 i)

end HTRange.A
