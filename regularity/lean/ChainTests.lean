import ChainStep

/-! The local rule includes both retained-label and protected-region
conditions. The window bound counts time displacement of all operations. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Smooth Prefix.Phase Module
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] {n m k p t j a : ℕ}

open Wall Refinement Refinement.Tuples Finsupp Diagram.Grid
variable [DecidableEq ι] [Nonempty ι] {D : Gate ι p t}
abbrev acting (ι : Type) [Fintype ι] := Diagram.vertical (Graph.act ι)
variable {R : DiagramFilling (acting ι) p} {l : List (Cuts p)}
    {z : Graph.Chains ι} {r b u : ℕ}

def spatialFee (p n : ℕ) :=
  2^n * Selectors.cost (Cuts p) (n+1) + 2^n * Selectors.width (Cuts p) n

def fixedFee (p : ℕ) := p+3 + ∑ n∈Finset.range (p+2), spatialFee p n

def fee (p c : ℕ) := fixedFee p + c * 2^(p+2)

lemma enough (u : n≤p+1) :
    spatialFee p n ≤ fixedFee p :=
  (Finset.single_le_sum (f:=spatialFee p) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le u))).trans (Nat.le_add_left _ _)

lemma track_fee (r : ℕ) (u : n≤p+1) :
    2^n * Selectors.cost (Cuts p) (n+1) ≤ fee p r :=
  (Nat.le_add_right _ _).trans ((enough u).trans (Nat.le_add_right _ _))

lemma slice_fee (r : ℕ) (u : n≤p+1) :
    2^n * Selectors.width (Cuts p) n ≤ fee p r :=
  (Nat.le_add_left _ _).trans ((enough u).trans (Nat.le_add_right _ _))

lemma face_fee (r : ℕ) (u : n+1≤p+2) : n+2 ≤ fee p r := by
  unfold fee fixedFee
  omega

namespace Control
variable (C : Control D R) {i : R.Index} {x : ι}

def cost (base : ℕ) := fee p (C.price (base + Cut.steps p))

def test (x : ι) (a b k : ℕ) (l : List (Cuts p)) (i : R.Index) (n : ℕ)
    (z : Graph.Chains ι) :=
  (C.label i).active ∧ R.stage i ≤ b+k ∧
    D.good (a+k) (R.stage i) ((C.label i).walls ∪ assign x l) n z

omit [DecidableEq ι] [Nonempty ι] in
lemma test_mono (e : k≤r) (w : C.test x a b k l i n z) :
    C.test x a b r l i n z :=
  ⟨w.1,w.2.1.trans (Nat.add_le_add_left e _),D.less Set.Subset.rfl
    (Nat.add_le_add_left e _) (by omega) w.2.2⟩

omit [DecidableEq ι] [Nonempty ι] in
lemma test_delete {v : List (Cuts p)} (w : C.test x a b k l i n z) (f : Face l v) :
    C.test x a b k v i n z :=
  ⟨w.1,w.2.1,D.less (Set.union_subset_union Set.Subset.rfl
    (show assign x v ⊆ assign x l from fun _ h => ⟨h.1,f.mem h.2⟩)) le_rfl le_rfl w.2.2⟩

end Control
end HaefligerThurston.Localize
