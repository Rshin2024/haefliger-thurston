import WallIdle

/-! The full formal resolution at any radius and truncation order,
with a single polynomial exponent uniform in the radius. -/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}

def formalResolution (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) :
    ∀ m, StageData ι H m
  | 0 => StageData.first _ (chosen ι H 0).choose_spec.1
  | n+1 => (formalResolution ι H n).advance _ (chosen ι H (n+1)).choose_spec.1

lemma idle_resolution (s : Schedule ι H N) (p : ℕ) (e : m ≤ N)
    (z : ¬s.Live 0) (k : ℕ) (i : (formalResolution ι H m).index) :
    ((formalResolution ι H m).test (s.withSym ∅) p e).label k i := by
  induction m with
  | zero =>
    revert i
    rw [formalResolution]
    intro i
    exact idle_layer s p e _ (chosen ι H 0).choose_spec.1 (chosen ι H 0).choose_spec.2 z k i
  | succ m ih =>
    revert i
    rw [formalResolution]
    intro i
    exact ⟨ih (Nat.le_of_succ_le e) i.1,
      idle_layer s p e _ (chosen ι H (m+1)).choose_spec.1 (chosen ι H (m+1)).choose_spec.2 z k i.2⟩

def uniformCost (ι : Type) [Fintype ι] [DecidableEq ι] (N p : ℕ) :=
  Test.spread (stride ι N p) p (scale ι N p N)

namespace StageData
variable (U : StageData ι H N) (s : Schedule ι H N) (p : ℕ)

def labels := (U.test s p le_rfl).labels U.height p (stride ι N p)

lemma grid : (U.test s p le_rfl).Grid s.formal (stride ι N p) where
  pos := stride_pos _ _ _
  equiv k W := by rw [U.clouds];exact Plan.top_iff s p k W

lemma row_bound (h : H.val ≤ M) :
    (s.formal.pool (poly M)).rows (U.labels s p) (U.X s.t).row (uniformCost ι N p) := by
  apply (U.grid s p).export_rows
  exact fun k i e a => U.rows s p le_rfl M h k i (e.trans (Nat.le_succ _)) a

lemma fill_bound (h : H.val ≤ M) :
    (s.formal.pool (poly M)).fast (U.labels s p) (U.X s.t) (U.fill s.t) (uniformCost ι N p) :=
  (U.grid s p).export_fill (U.fast s p le_rfl M h)

lemma active (k : ℕ) (i : U.index) : (U.labels s p).ok k i ↔
    (U.labels (s.withSym ∅) p).ok k i ∧ Supports s.sym (U.assigned i) := by
  dsimp only [labels,Test.labels]
  rw [U.symm]
  exact and_assoc.symm

lemma base_ok (k : ℕ) : (U.labels s p).ok k (U.base s.t).at0 :=
  ⟨(U.base s.t).low0.le.trans (Nat.zero_le _),U.root s p le_rfl _⟩

end StageData

theorem formal_estimates (s : Schedule ι H N) (p : ℕ) (h : H.val ≤ M) :
    let U := formalResolution ι H N
    (s.formal.pool (poly M)).rows (U.labels s p) (U.X s.t).row (uniformCost ι N p) ∧
    (s.formal.pool (poly M)).fast (U.labels s p) (U.X s.t) (U.fill s.t) (uniformCost ι N p) := by
  exact ⟨StageData.row_bound _ s p h,StageData.fill_bound _ s p h⟩

end HaefligerThurston.Fourier.Center
