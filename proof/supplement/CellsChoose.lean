import CellsContinuity

/-! Extending a lift by one dimension in a relative CW complex. -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric
open Topology Set RelCWComplex
variable {X E B : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace E] [TopologicalSpace B]
variable {C D : Set X} [RelCWComplex C D] {n d : ℕ}

def Interior (x : X) (a : cell C n) (z : Cell n) : Prop :=
  z.val ∈ ball (0 : Fin n → ℝ) 1 ∧ characteristic a z = x

omit [T2Space X] in
lemma Interior.mem {x : X} {a : cell C n} {z : Cell n} (h : Interior x a z) :
    x ∈ openCell n a := ⟨z.val,h.1,h.2⟩

omit [T2Space X] in
lemma Interior.distinct {x : X} {a b : cell C n} {s t : Cell n} (h : Interior x a s)
    (q : Interior x b t) : a = b ∧ s = t := by
  have he : a = b := by
    by_contra hne
    have neq : (⟨n,a⟩ : Σ i, cell C i) ≠ ⟨n,b⟩ := by simpa using hne
    exact Set.disjoint_left.mp (disjoint_openCell_of_ne neq) h.mem q.mem
  subst b
  refine ⟨rfl,Subtype.ext ((map n a).injOn ?_ ?_ (h.2.trans q.2.symm))⟩
  · rw [source_eq]; exact h.1
  · rw [source_eq]; exact q.1

lemma change_interior (C : Set X) {D} [RelCWComplex C D] (n : ℕ)
    (g : X → E) (h : cell C n → C(Cell n,E))
    (e : ∀ a t, h a (inc n t) = g (characteristic a (inc n t))) :
    ∃ f : X → E, EqOn f g (levels C n) ∧
      ∀ (a : cell C n) t, f (characteristic a t) = h a t := by
  classical
  have each (x : X) : ∃ y : E, (x ∈ levels C n → y = g x) ∧
      ∀ (a : cell C n) t, Interior x a t → y = h a t := by
    by_cases u : ∃ (a : cell C n) (t : Cell n), Interior x a t
    · obtain ⟨a,t,ht⟩ := u
      refine ⟨h a t,fun w => (Set.disjoint_left.mp (misses a) ht.mem w).elim,?_⟩
      intro b s hs
      obtain ⟨rfl,rfl⟩ := ht.distinct hs
      rfl
    exact ⟨g x,fun _ => rfl,fun a t i => (u ⟨a,t,i⟩).elim⟩
  choose f h₁ h₂ using each
  refine ⟨f,fun _ hx => h₁ _ hx,?_⟩
  intro a t
  rcases lt_or_eq_of_le (mem_closedBall.mp t.property) with ht|ht
  · exact h₂ _ _ _ ⟨mem_ball.mpr ht,rfl⟩
  let z : Skin n := ⟨t.val,mem_sphere.mpr ht⟩
  exact (h₁ _ (boundary_previous a z)).trans (e a z).symm

end HaefligerThurston.Cells
