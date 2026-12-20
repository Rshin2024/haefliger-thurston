import FiniteDirect.StripBasic

/-! Subobjects and chain support on a union or an intersection. -/
noncomputable section
namespace FiniteOrderTools.Strip

structure Part (X : Obj) where
  mem : ∀ {k : ℕ}, X.simplex k → Prop
  stable : ∀ {j k} (u : V j → V k) {x : X.simplex k}, mem x → mem (X.pull u x)

namespace Part
variable {X : Obj} {α : Type} {k : ℕ}

def obj (P : Part X) : Obj where
  simplex k := {x : X.simplex k // P.mem x}
  pull u x := ⟨X.pull u x.val,P.stable u x.property⟩
  pull_id x := Subtype.ext (X.pull_id x.val)
  pull_comp u v x := Subtype.ext (X.pull_comp u v x.val)

def incl (P : Part X) : Map P.obj X where
  app x := x.val
  natural _ _ := rfl

def union (P Q : Part X) : Part X where
  mem x := P.mem x ∨ Q.mem x
  stable u _ h := h.imp (P.stable u) (Q.stable u)

def inter (P Q : Part X) : Part X where
  mem x := P.mem x ∧ Q.mem x
  stable u _ h := ⟨P.stable u h.1,Q.stable u h.2⟩

def any (P : α → Part X) (S : Finset α) : Part X where
  mem x := ∃ i ∈ S, (P i).mem x
  stable u _ h := by
    obtain ⟨i,hi,e⟩ := h
    exact ⟨i,hi,(P i).stable u e⟩

def all (P : α → Part X) (S : Finset α) : Part X where
  mem x := ∀ i ∈ S, (P i).mem x
  stable u _ h := fun i hi => (P i).stable u (h i hi)

def Support (P : Part X) (z : X.Ch k) : Prop := ∀ x ∈ z.support, P.mem x

def AcyclicOn (P : Part X) (N : ℕ) : Prop :=
  ∀ p : ℕ, p+1 ≤ N → ∀ z : X.Ch (p+1), P.Support z → X.d p z = 0 →
    ∃ w : X.Ch (p+2), P.Support w ∧ X.d (p+1) w = z

end Part
end FiniteOrderTools.Strip
