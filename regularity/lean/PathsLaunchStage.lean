import PathsRouteInputs

/-!
# Pruning the actual sheet diagram

Keep the same index type. Every nonzero differential row of the
pruned matrix has a nonzero space of directions and a height strictly
below p. The omitted rows play no role in the given partial sums.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Graph Smooth Refinement Refinement.Tuples Sheets
open scoped Diagram Classical

structure Schedule where
  rho : ℕ → ℕ
  positive : ∀ i, 0 < rho i
  grows : Monotone rho

def Schedule.levels (s : Schedule) {I : Type} (stage : I → ℕ) : Levels I :=
  ⟨stage,s.rho,s.positive,s.grows,1⟩

namespace Launch
variable {ι : Type} [Fintype ι] {p t k b : ℕ} {D : Localize.Gate ι p t}
  {R : DiagramFilling (Sheets.W ι) p} {C : Localize.Control D R}
  {J : R.Index → List ι} {f : ℕ → ℕ}

def book (C : Localize.Control D R) (J : R.Index → List ι) : Manual ι R.Index p :=
  ⟨C.label,R.h,R.stage,J⟩

def live (C : Localize.Control D R) (i : R.Index) := (C.label i).active ∧ R.h i<p

lemma closed (C : Localize.Control D R) : Closed R.X (live C) := by
  intro i a j e
  have u := C.travels a.1 (a.2.le.trans (Nat.le_add_right _ _)) e
  exact ⟨u.1,(Wall.low_iff.mp (R.X.small _) _ e).trans a.2⟩

def matrix (C : Localize.Control D R) := (closed C).trim

def space (C : Localize.Control D R) (i : R.Index) : Spectrum.Space (Smooth.Space ι) :=
  if live C i ∨ R.h i=0 then (C.label i).directions else ⊤

lemma space_active {i : R.Index} (a : live C i) : space C i = (C.label i).directions :=
  ite_eq_left (.inl a)

lemma live_edge {i j : R.Index} (e : j ∈ ((matrix C).row i).support) :
    live C i ∧ live C j ∧ (C.label i).Edge (C.label j) := by
  have u := (closed C).active e
  exact ⟨u,(closed C).target e,(C.travels u.1 (u.2.le.trans (Nat.le_add_right _ _))
    ((closed C).prior e)).2⟩

lemma live_root (C : Localize.Control D R) (h : 0<p) : live C R.root :=
  ⟨C.root,by rw [R.bottom];exact h⟩

variable (a : Launch C J k b f)
include a

lemma signed (m : ℕ) : Terms ((book C J).columns D k) (f m) (R.pieces m) := by
  apply (a.terms m).relax
  rintro _ ⟨i,d,z,u,⟨x,y,q⟩,rfl⟩
  exact ⟨i,d,z,u,⟨⟨x,y⟩,q⟩,rfl⟩

lemma active (m : ℕ) : R.pieces m ∈ held (Bundle ι) (live C) :=
  Manual.active_input (a.signed m)

lemma filling (s : Schedule) :
    Filling (s.levels R.stage).stage ((W ι).totalGrade R.h (p+1)) ((W ι).run (matrix C))
      R.pieces (Finsupp.single R.root R.value) :=
  (closed C).filling _ a.active R.fill

omit a in
lemma frame_data [Nonempty ι] (C : Localize.Control D R) (s : Schedule) (h : p≤Fintype.card ι) :
    Setup (s.levels R.stage) (matrix C) (space C) R.keep := by
  refine ⟨(closed C).visible R.vis,(closed C).nearby R.np,?_,?_⟩
  · intro i
    by_cases u : live C i ∨ R.h i=0
    · rw [space,ite_eq_left u]
      apply (C.label i).nonzero (C.budget _)
      rcases u with u|u
      · exact u.2.trans_le h
      rw [u];exact Fintype.card_pos
    rw [space,ite_eq_right u];exact top_ne_bot
  intro i j e
  obtain ⟨x,y,t⟩ := live_edge e
  rw [space_active x,space_active y]
  exact Localize.Label.nested t

end Launch
end HaefligerThurston.Paths
