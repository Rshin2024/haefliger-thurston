import DirectSpheres
import RankOne

/-!
# The smooth Haefliger–Thurston conjecture

This proof is direct. The terminal statement has no geometric
premises. Its type is declared in SmoothConjecture.lean. The
all-basepoint assertion and the Euclidean sphere extension problem
are declared in DirectQuestion.lean.
-/
noncomputable section
namespace HaefligerThurston
open Geometric
open scoped Topology

/-- The homotopy fiber of the smooth germ derivative is 2n-connected. -/
theorem smooth : SmoothConjecture := by
  intro n hn
  rcases Nat.eq_or_lt_of_le hn with hn'|hn'
  · subst n
    exact direct_from_one 1 (by decide) rank_one_loop
  · exact direct_above_one n hn'

/-- Expanded statement at an arbitrary point of the fiber. -/
theorem all_frames (n : ℕ) (hn : 0 < n) (y : Framed n)
    (i : ℕ) (hi : i ≤ 2*n) : Subsingleton (π_ i (Framed n) y) :=
  (Direct.rim_null hn (smooth n hn)).all_points y i hi

end HaefligerThurston

namespace DirectQuestion

theorem answer : Connectivity := HaefligerThurston.all_frames

theorem extend : Extension :=
  fun n hn _ hi =>
    (HaefligerThurston.Direct.rim_null hn (HaefligerThurston.smooth n hn)).fills hi

theorem four : Four := HaefligerThurston.Direct.four

end DirectQuestion

#print HaefligerThurston.SmoothConjecture
#check HaefligerThurston.all_frames
#print DirectQuestion.Extension
#print DirectQuestion.Four
#print axioms HaefligerThurston.smooth
#print axioms HaefligerThurston.all_frames
#print axioms DirectQuestion.answer
#print axioms DirectQuestion.extend
#print axioms DirectQuestion.four
