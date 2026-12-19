import DiagramBalanceMap
import WallLinear

/-! A class of controlled families closed under the operations
used in the lift. No tests on the number of labels enter here. -/
noncomputable section
namespace HaefligerThurston.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples

open Wall Wall.Tuples
variable {s : Style π} {C : Cluster G} {W : Price} {Q : Menu W} {r p : ℕ}


structure Control (s : Style π) (C : Cluster G) where
  ok : ℕ → ∀ {X : Type}, Family π X → Prop
  weak : ∀ {k n : ℕ} {X : Type} {F : Family π X}, k ≤ n → ok k F → ok n F
  unit : ∀ k, ok k (Family.point π Unit 1)
  section_ok : ∀ {k} {X : Type} (f : X → G) {U}, C.good k U → (∀ x, f x ∈ U) →
    ok (k+1) (s.simplexFamily.pull f)
  path : ∀ {k} {X : Type} {F : Family π X}, ok k F → ok (k+1) (s.path F)
  project : ∀ {k} {X : Type} {F : Family π X}, ok k F →
    ∃ U, C.good (k+1) U ∧ ∀ x, F.vertex x ∈ U
  join : ∀ {k} {X Y : Type} {F : Family π X} {H : Family π Y}, ok k F → ok k H →
    ok (k+1) (F.join H)

namespace Control
variable (c : Control s C) (Q : Menu W)

def atom (k : ℕ) (a : Chains π) :=
  ∃ (X : Type) (F : Family π X) (x : Normal X) (n : ℕ), c.ok k F ∧ n ≤ Q.depth k ∧
    Refinement.Tuples.atom Set.univ n x ∧ a = draw F x

lemma increase {a : Chains π} (e : k ≤ r) (h : c.atom Q k a) : c.atom Q r a := by
  obtain ⟨X,F,x,n,u,g,v,w⟩ := h
  exact ⟨X,F,x,n,c.weak e u,g.trans (Q.mono e),v,w⟩

lemma point (k : ℕ) : c.atom Q k 1 :=
  ⟨Unit,Family.point π Unit 1,simplex [()],0,c.unit k,Nat.zero_le _,⟨_,rfl,fun _ _ => trivial,rfl⟩,rfl⟩

end Control
end HaefligerThurston.Diagram
