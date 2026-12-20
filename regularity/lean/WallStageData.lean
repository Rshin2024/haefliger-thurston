import WallExport
import FourierCenterSymmetry

/-! A matrix and a simultaneous family of tests, for every clock
allowance and common translation symmetry. The matrix is indexed
by nominal radius, precision and the real clock value alone. -/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}


def beginRate (ι : Type) [Fintype ι] (N p : ℕ) :=
  max (1 + (p+1)*Test.rowFactor (p+1)) (1+widthExponent ι N p)

def perLayer (ι : Type) [Fintype ι] (N p : ℕ) :=
  Relative.central p (Test.rowFactor (p+1)) (widthExponent ι N p)

def scale (ι : Type) [Fintype ι] (N p : ℕ) : ℕ → ℕ
  | 0 => beginRate ι N p
  | m+1 => Relative.Efficient.nextCost p (scale ι N p m) (perLayer ι N p)

structure StageData (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m : ℕ) where
  index : Type
  height : index → ℕ
  assigned : index → Finset (ι → ℤ)
  rank : ∀ i, (assigned i).card ≤ height i
  size : ∀ N, m ≤ N → ∀ i, ∀ k ∈ assigned i, ‖k‖ ≤ nominal H.val (N+2)
  X : ℝ → Matrix (shape (F ι H m)) height
  base : ∀ t, Mark (X t)
  fill : ∀ t, (X t).Filler
  test : ∀ {N}, Schedule ι H N → ℕ → m ≤ N → Test index (F ι H m)
  clouds : ∀ {N} (s : Schedule ι H N) p (e : m ≤ N), (test s p e).cloud = Plan.cluster s p e
  symm : ∀ {N} (s : Schedule ι H N) p (e : m ≤ N) k i, (test s p e).label k i ↔
    (test (s.withSym ∅) p e).label k i ∧ Supports s.sym (assigned i)
  root : ∀ {N} (s : Schedule ι H N) p (e : m ≤ N), (test s p e).rooted (base s.t)
  rows : ∀ {N} (s : Schedule ι H N) p (e : m ≤ N) (M : ℕ), H.val ≤ M →
    (test s p e).limited height (X s.t).row M (p+1) (scale ι N p m)
  fast : ∀ {N} (s : Schedule ι H N) p (e : m ≤ N) (M : ℕ), H.val ≤ M →
    (test s p e).quick (X s.t) (fill s.t) M p (scale ι N p m)

end HaefligerThurston.Fourier.Center
