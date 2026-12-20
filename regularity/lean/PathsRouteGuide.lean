import PathsGuideGuard

/-!
# A concrete guide for normalized colored chains

The stage labels require all forgetting kernels simultaneously.
The position splitting is exactly the degreewise inclusion-exclusion
map on the unnormalized palette section.
-/

noncomputable section
namespace HaefligerThurston.Paths.Manual
open Fourier Fourier.Graph Smooth Refinement Refinement.Tuples Localize Sheets
open scoped Diagram Classical

variable {ι I : Type} [Fintype ι] {p t k r n m j : ℕ}
  {B : Manual ι I p} {D : Localize.Gate ι p t} {i l : I}
  {a : Gauge.Tag ι} {z : Bundle ι}

variable [DecidableEq ι] [Nonempty ι]

def rawGuide (B : Manual ι I p) (D : Localize.Gate ι p t) (k : ℕ)
    (v : k+Paths.reserve p≤t) : Guide (B.motion D) (W ι) where
  mark r := B.token D (level p k r)
  face r := B.token D (stageBefore p k r)
  weaken _ _ e := Joint.group.relax e (Nat.sub_le _ _)
  grade _ _ := Joint.group.grade
  idle := by
    intro r i d z h _ e
    apply Joint.group.relax e
    rw [← after_prepare h.le k]
    have a := preparation h.le k
    omega
  down h t e := lower v h.le t e
  act h n g e := action v h n g e
  split := by
    intro r i d h u
    have e := Joint.splits D (B.stage i) (B.label i).walls (B.list i)
      (before_limit v r) (u.trans (Nat.le_succ _))
    rw [after_split] at e
    exact e.change (fun _ => id) (fun _ => id) (split_le u)

def guide (B : Manual ι I p) (D : Localize.Gate ι p t) (k : ℕ)
    (v : k+Paths.reserve p≤t) : Guide (B.motion D) (W ι) :=
  (B.rawGuide D k v).guard B.permit (B.edge_permit D)

omit [DecidableEq ι] [Nonempty ι] in
lemma lower_start (v : k+Paths.reserve p≤t) : k<t := by
  unfold Paths.reserve at v
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega)) v

lemma initial_marks (v : k+Paths.reserve p≤t) (hi : B.permit i)
    (b : Terms (B.saved D k i p) m z) (h : memberOf (B.list i) z) :
    Terms ((B.guide D k v).face p i p) (m*2^p) z := by
  have g := Joint.extract b (lower_start v) (by omega) h
  apply g.relax
  intro a e
  refine ⟨hi,?_⟩
  change B.token D (stageBefore p k p) i p a
  apply Joint.group.relax e
  have q := after_split p k p
  have t := budget_step (Nat.le_succ p) k
  have l : k+1≤level p k (p+1) := Nat.le_add_right _ _
  omega

end HaefligerThurston.Paths.Manual
