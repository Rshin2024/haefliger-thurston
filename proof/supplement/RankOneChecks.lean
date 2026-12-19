import RankOne

/-! Type and axiom checks for the rank-one loop theorem. -/
open HaefligerThurston.Geometric
open scoped Topology

example : Subsingleton (π_ 1 (Framed 1) (basepoint 1)) := rank_one_loop
example (x : Framed 1) : Subsingleton (π_ 1 (Framed 1) x) := rank_one_loop_at x

#print axioms rank_one_arrows
#print axioms HaefligerThurston.Geometric.extract
#print axioms RankOne.cancel_left
#print axioms RankOne.cancel_right
#print axioms RankOne.parallel
#print axioms RankOne.pi_one
#print axioms RankOne.Guided.transfer
#print axioms RankOne.follow_segment
#print axioms RankOne.Guided.loop
#print axioms RankOne.trace_lift
#print axioms RankOne.loops_of_guided
#print axioms RankOne.arc_triangle
#print axioms RankOne.show_corner
#print axioms RankOne.side_restrict
#print axioms RankOne.Connector.route_class
#print axioms RankOne.Connector.via_eq
#print axioms RankOne.Connector.guided
#print axioms RankOne.Connector.loops
#print axioms RankOne.row_mark
#print axioms RankOne.row_edge_cont
#print axioms RankOne.identity_side
#print axioms RankOne.rev_triangle
#print axioms RankOne.Connector.reverse
#print axioms RankOne.Connector.move
#print axioms RankOne.slope_ne
#print axioms RankOne.sign_local
#print axioms RankOne.blend_unit
#print axioms RankOne.mix_cont
#print axioms RankOne.joinLabel_cont
#print axioms RankOne.access_cont
#print axioms RankOne.at_reference
#print axioms RankOne.crosses
#print axioms RankOne.joined_normal
#print axioms RankOne.other_orientation
#print axioms RankOne.coherent
#print axioms RankOne.conclusion
#print axioms rank_one_loop_at
#print axioms rank_one_loop
