import ChainInitial

/-! All properties needed to repeat the spatial cut construction
with exactly the same analytic envelope. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Smooth Prefix.Phase Module
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] {n m k p t j a : ℕ}

open Wall Refinement Refinement.Tuples Finsupp Diagram.Grid
variable [DecidableEq ι] [Nonempty ι] {D : Gate ι p t}
variable {R : DiagramFilling (acting ι) p} {l : List (Cuts p)}
    {z : Graph.Chains ι} {r b u : ℕ}

namespace Control
variable {C : Control D R} {f : ℕ → ℕ}

lemma under (m p a : ℕ) : cap p a m + Cut.steps p ≤ m + 2*(a+Cut.steps p) := by
  unfold cap look Cut.Division.radius Cut.steps Cut.passes
  omega

theorem Pass.step (h : C.Pass a b f) (x : ι) (e : a + Cut.steps p ≤ t) :
    (C.guard x).Pass (a+Cut.steps p) b (C.update a b f) := by
  refine ⟨e,?_,h.original,?_⟩
  · change (C.label R.root).walls ∪ assign x [primary p] ⊆ primaryWalls ι p
    apply Set.union_subset h.clean
    exact fun _ g => List.mem_singleton.mp g.2
  intro m
  have w := (C.allowance x (cap p a m) e).transfer le_rfl (primary p)
    (h.old x m) (h.init x (cap p a m))
  apply w.relax
  rintro _ ⟨i,n,z,u,b,rfl⟩
  refine ⟨i,n,z,u,?_,rfl⟩
  change C.test x a (cap p a m) (Cut.steps p) (Cut.embed i).1 i.2 n z at b
  exact ⟨b.1,b.2.1.trans (under m p a),b.2.2⟩

def sequence (R : DiagramFilling (acting ι) p) : List ι → DiagramFilling (acting ι) p
  | [] => R
  | x::l => once (sequence R l) x

def series (C : Control D R) : (l : List ι) → Control D (sequence R l)
  | [] => C
  | x::l => (series C l).guard x

omit [DecidableEq ι] [Nonempty ι] in
lemma keeps (l : List ι) : (sequence R l).value = R.value := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

lemma covers_series (C : Control D R) (l : List ι) :
    (C.series l).covers {x | x∈l} := by
  induction l with
  | nil => exact fun _ _ h => False.elim (List.not_mem_nil h)
  | cons x l e =>
    have f : {j | j∈x::l} = insert x {j | j∈l} := by ext;simp
    rw [f]
    exact (C.series l).covers_cut x (Gate.division x) e

def totalCost (C : Control D R) (b : ℕ) (f : ℕ → ℕ) : List ι → ℕ → ℕ
  | [] => f
  | _::l => (C.series l).update (l.length * Cut.steps p) b (totalCost C b f l)

theorem Pass.iterate (h : C.Pass 0 b f) (l : List ι) (e : l.length * Cut.steps p ≤ t) :
    (C.series l).Pass (l.length * Cut.steps p) b (C.totalCost b f l) := by
  induction l with
  | nil => rw [List.length_nil,zero_mul];exact h
  | cons x l ih =>
    rw [List.length_cons,Nat.succ_mul] at e ⊢
    exact (ih (by omega)).step x e

end Control
end HaefligerThurston.Localize
