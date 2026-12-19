import CellsAttachment
import CellsHomotopy
import CellsBlock
import CellsRotation

/-! Product cell extension over the matrix special orthogonal group.
This proof does not use triangulability or a CW instance for SO(n). -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric

variable {Y P Q : Type} [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    {j n : ℕ}

open LoopComparison

def dimension : ℕ → ℕ
  | 0 => 0
  | l+1 => dimension l + l

lemma twice_dim (n : ℕ) : 2 * dimension n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dimension]
    nlinarith [ih]

lemma fills_disk {y : Y} {d : ℕ} (h : Through y d)
    (hj : 0 < j) (hjd : j ≤ d+1) (f : C(Skin j,Y)) :
    ∃ g : C(Cell j,Y), ∀ z, g (inc j z) = f z := by
  obtain _|k := j
  · exact (Nat.lt_irrefl _ hj).elim
  have hz := h 0 (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos k with e|e
  · subst k
    exact zero_sphere_extension hz f
  exact fill_sphere e hz (h k (by omega)) f

lemma one_family {y : Y} {d : ℕ} (h : Through y d) (hj : 0 < j) (hjd : j ≤ d+1) :
    FamilyFills Y (SO 1) j := by
  intro f
  let a : C(Skin j,Y) := ⟨fun t => f (t,1),by fun_prop⟩
  obtain ⟨g,hg⟩ := fills_disk h hj hjd a
  refine ⟨g.comp ContinuousMap.fst,fun t p => ?_⟩
  have he : p = 1 := so_one.elim _ _
  subst p
  exact hg t

theorem rotations {y : Y} {d : ℕ} (h : Through y d) (n : ℕ) (hn : 1 ≤ n) :
    CompactSpace (SO n) ∧
      ∀ j : ℕ, 0 < j → dimension n + j ≤ d+1 → FamilyFills Y (SO n) j := by
  induction n, hn using Nat.le_induction with
  | base =>
    let _ := so_one
    refine ⟨inferInstance,fun j hj hjd => one_family h hj ?_⟩
    exact (Nat.le_add_left _ _).trans hjd
  | succ n hn ih =>
    let _ := ih.1
    obtain ⟨A,hs,he,hb⟩ := radial_rotations n hn
    let a := rotation_attach hn A hs he hb
    refine ⟨a.compact,?_⟩
    intro j hj hjd
    rw [dimension] at hjd
    exact a.extend (ih.2 j hj (by omega)) (ih.2 (j+n) (by omega) (by omega))

end HaefligerThurston.Cells
