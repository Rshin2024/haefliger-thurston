import Peak.AFlatDefs
import Peak.CGroup

/-! The finite extraction and its limiting action on increment classes. -/
noncomputable section
namespace Peak.A

def actor (d : Shape) : Subgroup (Maps d) where
  carrier := {g | uniformD g}
  one_mem' := uniformD_one
  mul_mem' := uniformD.mul
  inv_mem' := uniformD.inv

abbrev El (d : Shape) := ↥(actor d)
abbrev Alpha (d : Shape) := El d → Fin d.p → ℝ

variable {d : Shape}

def inc (α : Alpha d) (g a : El d) (i : Fin d.p) : ℝ := α (g*a) i - α a i

def Same (α : Alpha d) (a b : El d) : Prop := ∀ g i, inc α g a i = inc α g b i

structure Laws (F : Fin d.p → El d) (H : Finset (El d)) (K : El d → ℝ)
    (B : ℝ) (S : Set (El d)) (α : Alpha d) : Prop where
  bound : ∀ g i, |α g i| ≤ K g
  zero : ∀ g, flat (forms g.val) → ∀ a ∈ S, ∀ i, inc α g a i = 0
  hit : ∀ j i, inc α (F j) 1 i = if i = j then 1 else 0
  support : ∀ a ∈ S, Same α a 1 ∨ ∀ j i, inc α (F j) a i = 0
  energy : ∀ g ∈ H, ∀ i, ∀ s : Finset (El d), (↑s : Set (El d)) ⊆ S →
    Set.Pairwise (↑s : Set (El d)) (fun a b => ¬ Same α a b) →
    ∑ a ∈ s, |inc α g a i| ^ d.p ≤ B

open scoped Classical in
structure Orbit (F : Fin d.p → El d) (H : Finset (El d)) where
  Q : Type
  point : Q
  act : El d → Equiv.Perm Q
  one : ∀ a, act 1 a = a
  mul : ∀ g h a, act (g*h) a = act g (act h a)
  W : El d → Q → Fin d.p → ℝ
  rule : ∀ g h a i, W (g*h) a i = W g (act h a) i + W h a i
  sum : ∀ g ∈ H, ∀ i, Summable (fun a => |W g a i| ^ d.p)
  zero : ∀ g, flat (forms g.val) → ∀ a i, W g a i = 0
  hit : ∀ j a i, W (F j) a i = if i = j ∧ a = point then 1 else 0

end Peak.A
