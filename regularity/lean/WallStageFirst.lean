import WallStageData

/-! The first coefficient is the whole abelian group at precision two. -/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}


namespace StageData

def first (b : Layer ι H 0) (hb : b.Valid (stages ι H 0)) : StageData ι H 0 where
  index := b.index
  height := b.size
  assigned := axes b
  rank := axes_rank b
  size _ e i := axes_norm b i e
  X _ := initialMatrix b
  base _ := initialMark b
  fill _ := (initialCon b).fill
  test s p e := Plan.test s p e b hb
  clouds _ _ _ := rfl
  symm s p e k i := Plan.label_iff s p e b hb k i
  root s p _ := Plan.initial_root s p b hb
  rows s p _ M _ :=
    Test.limited_more (Test.rows_limited M (Plan.initial_rows s p b hb)) (le_max_left _ _)
  fast {N} s p e M h := by
    intro k n q z a
    have u := Plan.initial_bounded s p b hb k n q z a
    have v := width_le ι p e h
    have d : widthExponent ι N p ≤ scale ι N p 0 :=
      (Nat.le_add_left _ _).trans (le_max_right _ _)
    have d' : 1 ≤ scale ι N p 0 := (Nat.le_add_right _ _).trans (le_max_left _ _)
    exact Test.raise_cost (Nat.add_le_add_left d' _)
      (v.trans (Nat.pow_le_pow_right (by omega) d)) u

end StageData
end HaefligerThurston.Fourier.Center
