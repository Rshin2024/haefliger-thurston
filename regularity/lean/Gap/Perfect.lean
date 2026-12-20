import Gap.QScalar
import FiniteCritical.Line
import FiniteCritical.ComponentH1

/-! # Perfectness and simplicity, including the critical order -/
noncomputable section
namespace FinitePerfect
open Critical Critical.Component CategoryTheory.Limits

theorem quantitative (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) (R : ℝ) (hR : 1 < R) :
    LocalClaim (EuclideanSpace ℝ (Fin n)) r R := by
  let _ : NeZero n := ⟨hn.ne'⟩
  exact ((Gap.local_fixed n r hn hr).indexed hr hR).claim hr hR

theorem perfect (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    commutator (component (EuclideanSpace ℝ (Fin n)) r) = ⊤ := by
  let _ : NeZero n := ⟨hn.ne'⟩
  exact Component.perfect hr (Gap.local_fixed n r hn hr)

theorem simple (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    IsSimpleGroup (component (EuclideanSpace ℝ (Fin n)) r) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  exact Component.simple hr (Gap.local_fixed n r hn hr)

theorem paths (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    commutator (PathGroup (EuclideanSpace ℝ (Fin n)) r) = ⊤ := by
  let _ : NeZero n := ⟨hn.ne'⟩
  exact Component.path_perfect hr (Gap.local_fixed n r hn hr)

theorem H_one (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    IsZero ((source (EuclideanSpace ℝ (Fin n)) r).homology (ModuleCat.of ℤ ℤ) 1) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  exact source_H1 hr (Gap.local_fixed n r hn hr)

theorem critical (n : ℕ) (hn : 0 < n) :
    commutator (component (EuclideanSpace ℝ (Fin n)) (n+1)) = ⊤ ∧
    IsSimpleGroup (component (EuclideanSpace ℝ (Fin n)) (n+1)) ∧
    commutator (PathGroup (EuclideanSpace ℝ (Fin n)) (n+1)) = ⊤ :=
  ⟨perfect n (n+1) hn (Nat.succ_pos _),simple n (n+1) hn (Nat.succ_pos _),
    paths n (n+1) hn (Nat.succ_pos _)⟩

theorem full_line (r : ℕ) (hr : 1 ≤ r) :
    commutator (Line.compactGroup r) = ⊤ ∧ IsSimpleGroup (Line.compactGroup r) :=
  ⟨Line.perfect_of_equiv (Line.realEquiv hr) (perfect 1 r Nat.one_pos hr),
   (Line.realEquiv hr).isSimpleGroup_congr.mpr (simple 1 r Nat.one_pos hr)⟩

theorem C2_line :
    commutator (Line.compactGroup 2) = ⊤ ∧ IsSimpleGroup (Line.compactGroup 2) :=
  full_line 2 (by decide)

#print axioms quantitative
#print axioms perfect
#print axioms simple
#print axioms paths
#print axioms H_one
#print axioms critical
#print axioms full_line
#print axioms C2_line

end FinitePerfect
