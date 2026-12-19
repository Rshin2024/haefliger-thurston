import PathsLaunchStage

/-!
# Original plot occurrence lists as directed route labels

Only surviving row objects need to have compatible sheet lists.
Filter whole inactive destinations before converting the surviving
actor simplices to the normalized basis.
-/

noncomputable section
namespace HaefligerThurston.Paths.Launch
open Fourier Fourier.Graph Smooth Refinement Refinement.Tuples Sheets
open Finsupp (single singleAddHom)
open scoped Diagram Classical

variable {ι : Type} [Fintype ι] {p t k b : ℕ} {D : Localize.Gate ι p t}
  {R : DiagramFilling (Sheets.W ι) p} {C : Localize.Control D R}
  {J : R.Index → List ι} {f : ℕ → ℕ}

def row (C : Localize.Control D R) (n : ℕ) := C.price n+1
def column (p : ℕ) (f : ℕ → ℕ) (n : ℕ) := f n * 2^(p+1)

variable (a : Launch C J k b f)
include a

lemma portion {i j : R.Index} (u : live C i) (e : j ∈ (R.X.row i).support)
    {n : ℕ} {z : Gauge.Tag ι} (h : Localize.portion D C.label R.stage i j n z) :
    (book C J).Word D i j n z := by
  obtain ⟨_,w,v,F,g,rfl⟩ := h
  have leg : (book C J).Leg D i j F :=
    ⟨u,closed C i u j e,Wall.low_iff.mp (R.X.small i) j e,v,w,a.restrict _ _ e,g⟩
  exact ⟨F,leg.route,rfl⟩

lemma active_row (s : Schedule) {i : R.Index} (u : live C i) :
    Terms (((book C J).motion D).rowAtom (s.levels R.stage) R.h i)
      (C.price (R.stage i)) (R.X.row i) := by
  by_cases z : R.h i=0
  · rw [Left.row_zero _ _ z];exact Terms.empty
  let keep := fun j => j ∈ (R.X.row i).support
  have eq : Finsupp.filterAddHom keep (R.X.row i) = R.X.row i :=
    (Finsupp.filter_eq_self_iff ..).mpr (fun _ h => Finsupp.mem_support_iff.mpr h)
  have r := C.row i u.1 (by have := u.2;omega)
  rw [←eq,← mul_one (C.price _)]
  apply r.map
  rintro _ ⟨j,n,z',b,h,rfl⟩
  change Terms _ 1 (Finsupp.filter keep (single j z'))
  by_cases e : keep j
  · rw [Finsupp.filter_single_of_pos keep e]
    rcases (a.portion u e h).label with hz|⟨l,x,v,w⟩
    · rw [hz,Finsupp.single_zero];exact Terms.empty
    exact Terms.single ⟨j,l,x,by omega,R.np _ _ e,by rw [w]⟩
  rw [Finsupp.filter_single_of_neg keep e];exact Terms.empty

lemma rows (s : Schedule) (i : R.Index) :
    Terms (((book C J).motion D).rowAtom (s.levels R.stage) R.h i)
      (row C (R.stage i)) ((matrix C).row i) := by
  by_cases u : live C i
  · rw [matrix,(closed C).row_eq u]
    exact (a.active_row s u).enlarge (Nat.le_succ _)
  rw [matrix,(closed C).row_empty u];exact Terms.empty

variable [Nonempty ι] [DecidableEq ι]

theorem prepare (s : Schedule) (v : k+Paths.reserve p≤t) :
    ((book C J).guide D k v).Ready (matrix C) (s.levels R.stage)
      R.pieces (row C) (column p f) :=
  ⟨fun _ _ e => Nat.succ_le_succ (C.mono e),fun _ => Nat.succ_pos _,a.rows s,
    fun m => Manual.input_cost v (a.signed m) (a.marked m)⟩

lemma primary (v : k+Paths.reserve p≤t) :
    Terms (((book C J).guide D k v).face p R.root p) (b * 2^p) R.value := by
  apply Manual.initial_marks v (.inr R.bottom)
  · change Terms (Color.Saved D k (R.stage R.root) _ _) b R.value
    rw [R.first];exact a.original
  change memberOf (J R.root) R.value
  rw [a.root];exact a.initial

end HaefligerThurston.Paths.Launch
