import PlaceRelabelCompose

/-!
# The address routing schedule for a partial relabeling

Only the source and its chosen image are routed. The larger placement
is compared at the endpoint by adjoining identity entries, so there
is no extra growth assumption on a union of schedules.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray Filter Real
open Assembly.Address (All Addresses Separated address destination)

variable {I J S : Type} {a : Weight I} {b : Weight J} {B : Plan I S} {C : Plan J S}
  {f : Relabel a b}

structure Numbered (B : Plan I S) where
  label : I → ℕ
  location : ∀ i, B.q i = label i
  apart : ∀ i j, B.owner i = B.owner j → i ≠ j →
    label i + 10 ≤ label j ∨ label j + 10 ≤ label i

lemma Numbered.cost (X : Numbered B) (h : B.Suitable a) :
    Assembly.Rates.Cost a.val (fun i => (X.label i : ℝ) + 2) := by
  rw [← h.weight]
  have he : Assembly.Rates.Cost B.A B.q := B.positions.2
  simpa only [X.location] using he.add (Assembly.Rates.Cost.constant B.A 2
    (by norm_num)) B.nonneg

namespace Relabel

structure Parallel (f : Relabel a b) (B : Plan I S) (C : Plan J S) : Prop where
  owner : ∀ i, C.owner (f.slot i) = B.owner i
  first : C.L = B.L
  second : C.D = B.D

namespace Parallel

variable (g : Parallel f B C) (X : Numbered B) (Y : Numbered C)

def paths (g : Parallel f B C) (X : Numbered B) (Y : Numbered C) (s : S) :
    Addresses (Fiber B.owner s) where
  old i := X.label i.val
  new i := Y.label (f.slot i.val)
  fromSep i j h := X.apart _ _ (i.property.trans j.property.symm)
    (fun e => h (Subtype.ext e))
  toSep i j h := Y.apart _ _ (by rw [g.owner,g.owner,i.property,j.property])
    (fun e => h (Subtype.ext (f.slot.injective e)))

theorem schedule (hB : B.Suitable a) (hC : C.Suitable b) :
    Schedule (g.paths X Y) (rowWeight a B.owner).val B.L B.D where
  cost := {
    positive := fun i => (a.positive i.2.val).le
    proper := (rowWeight a B.owner).proper
    growth := row_growth B.owner (by rw [← hB.weight];exact B.growth)
    fixed := (flatten a B.owner).cost (X.cost hB)
    moved := (flatten a B.owner).cost (f.cost (Y.cost hC)) }
  lower := B.lower
  middle := B.middle
  floor i := by
    change B.L i.1 ≤ a.val i.2.val
    rw [← hB.weight,← congrArg B.L i.2.property]
    exact B.floor _
  cap i := by
    change B.D i.1 ≤ a.val i.2.val
    rw [← hB.weight,← congrArg B.D i.2.property]
    exact B.cap _

theorem start (hB : B.Suitable a) (hC : C.Suitable b) :
    (flatten a B.owner).SamePlace (direct (g.schedule X Y hB hC) (old (g.paths X Y))) B where
  owner i := i.2.property
  first := rfl
  second := rfl
  location i := by
    rw [direct_old]
    exact X.location i.2.val

theorem finish (hB : B.Suitable a) (hC : C.Suitable b) :
    (f.comp (flatten a B.owner)).SamePlace
      (direct (g.schedule X Y hB hC) (new (g.paths X Y))) C where
  owner i := (g.owner i.2.val).trans i.2.property
  first := g.first
  second := g.second
  location i := by
    rw [direct_new]
    exact Y.location _

end Parallel
end Relabel
end HaefligerThurston.Placement.Linear
