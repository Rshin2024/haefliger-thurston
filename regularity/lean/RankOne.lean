import RankOneSolution
import LineArrows

/-! The smooth framed germ space in rank one has trivial fundamental group. -/
noncomputable section
namespace HaefligerThurston.Geometric
open scoped Topology

theorem rank_one_loop_at (x : Framed 1) : Subsingleton (π_ 1 (Framed 1) x) := by
  obtain ⟨q,hs,ht,hi,hd,ha⟩ := rank_one_arrows
  exact RankOne.conclusion q hs ht hi hd ha x

theorem rank_one_loop : Subsingleton (π_ 1 (Framed 1) (basepoint 1)) :=
  rank_one_loop_at _

end HaefligerThurston.Geometric
