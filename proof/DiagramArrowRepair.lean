import DiagramDiscrepancy

/-! Kernel and cycle conditions on lower columns. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement
variable {I J K : Type} {A R : Type} [Ring A] [Ring R]
    {D : DGA A} {C : DGA R} {L : Shape D} {M : Shape C}
    {φ : Map L M} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {X' : Matrix M h} {Y' : Matrix M l}
    {x : I →₀ A} {y : J →₀ A} {g : I → J →₀ A}

namespace Split
variable (s : Split φ) (F : Arrow X' Y')


def Ready (g : I → J →₀ A) (n : ℕ) :=
  SameDegree L h l g ∧ Agrees (s.lifted X') (s.lifted Y') g n ∧
    ∀ i, h i < n → φ.send (g i) = F.row i

variable {s F} (u : s.Ready F g n) {i : I} (e : h i ≤ n)
include u e

lemma defect_kernel :
    φ.send (s.discrepancy F g i) = 0 := by
  have a := low_mono e ((s.lifted X').small i)
  rw [discrepancy,map_sub,Matrix.passes _ _ _ (s.port Y'),section_send,apply_sent u.2.2 a,
    lifted_projects,F.chain,sub_self]

lemma defect_cycle :
    (s.lifted Y').d (s.discrepancy F g i) = 0 := by
  have a := low_mono e ((s.lifted X').small i)
  rw [discrepancy,map_sub,Matrix.square,apply_chain u.1 u.2.1 a,
    show (s.lifted X').d ((s.lifted X').row i) = 0 from (s.lifted X').flat i,map_zero,sub_zero]

lemma defect_fill :
    (s.lifted Y').d (s.solve l (s.lifted Y').row (h i) (s.discrepancy F g i)) =
      s.discrepancy F g i := by
  by_cases t : h i=0
  · rw [discrepancy_zero _ _ _ t,map_zero,map_zero]
  have a := depth (s.discrepancy_grade F u.1 i)
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr t)] at a
  exact s.solve_kernel (s.lifted Y').small (s.lifted Y').homogeneous
    (g':=Y'.row) (fun j _ => s.lifted_projects Y' j) ((s.lifted Y').flat_all _) a
    (defect_kernel u e) (defect_cycle u e)

theorem repair_commutes :
    (s.lifted Y').d (s.repairArrow F g i) = applyRows g ((s.lifted X').row i) := by
  rw [repairArrow,map_sub,defect_fill u e,discrepancy,sub_sub_cancel]

end Split
end HaefligerThurston.Wall
