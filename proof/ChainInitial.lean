import ChainAllowance

/-! The original compact support stays on the primary cuts. A
single estimate is used on the entire finite truncation at level m. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Smooth Prefix.Phase Module
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] {n m k p t j a : ℕ}

open Wall Refinement Refinement.Tuples Finsupp Diagram.Grid
variable [DecidableEq ι] [Nonempty ι] {D : Gate ι p t}
variable {R : DiagramFilling (acting ι) p} {l : List (Cuts p)}
    {z : Graph.Chains ι} {r b u : ℕ}

def primaryWalls (ι : Type) (p : ℕ) : Markers ι p := {z | z.2 = primary p}

def once (R : DiagramFilling (acting ι) p) (x : ι) :=
  R.cut (Gate.division x) (primary p)

def look (p m : ℕ) := m + Cut.Division.radius p 1
def cap (p a m : ℕ) := look p m + 2*a

namespace Control
variable (C : Control D R) {i : R.Index} {x : ι}

def bill (a m : ℕ) (i : R.Index) (n : ℕ) (z : Graph.Chains ι) :=
  (C.label i).active ∧ R.stage i ≤ m+2*a ∧ D.good a (R.stage i) (C.label i).walls n z

def guard (C : Control D R) (x : ι) : Control D (once R x) :=
  C.cut x (Gate.division x)

def update (C : Control D R) (a b : ℕ) (f : ℕ→ℕ) (m : ℕ) :=
  (f (look p m)+b) * Cut.charge (Cuts p) p (C.cost (cap p a m))

structure Pass (C : Control D R) (a b : ℕ) (f : ℕ → ℕ) : Prop where
  allowed : a≤t
  clean : (C.label R.root).walls ⊆ primaryWalls ι p
  original : Terms (D.good 0 0 (primaryWalls ι p) p) b R.value
  terms : ∀ m, Terms (Cut.entry R.h (C.bill a m) (p+1)) (f m) (R.pieces m)

namespace Pass
variable {C : Control D R} {f : ℕ→ℕ} (h : C.Pass a b f)

omit [DecidableEq ι] [Nonempty ι] in
lemma init (x : ι) (m : ℕ) (h : C.Pass a b f) :
    Terms (Cut.entry R.h (C.test x a m 0 [primary p]) p) b R.source := by
  apply h.original.change (singleAddHom R.root)
  intro y hy
  refine ⟨R.root,p,y,by rw [R.bottom,zero_add],⟨C.root,by rw [R.first];omega,?_⟩,rfl⟩
  rw [R.first]
  apply D.less _ (Nat.zero_le _) (by omega) hy
  apply Set.union_subset h.clean
  intro i e
  exact List.mem_singleton.mp e.2

omit [DecidableEq ι] [Nonempty ι] in
lemma old (x : ι) (m : ℕ) (h : C.Pass a b f) :
    Terms (Cut.entry R.h (C.test x a (cap p a m) 0 []) (p+1))
      (f (look p m)) (R.pieces (look p m)) := by
  apply (h.terms (look p m)).relax
  rintro _ ⟨i,n,z,e,⟨w,k,q⟩,rfl⟩
  refine ⟨i,n,z,e,⟨w,k,?_⟩,rfl⟩
  have l : assign x ([]:List (Cuts p)) = ∅ := by ext;simp [assign]
  rw [l,Set.union_empty]
  exact q

end Pass
end Control
end HaefligerThurston.Localize
