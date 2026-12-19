import HTApplications
import TransportAnswer
import OrthoBarChecks
import PlainCompareChecks
import AboveChecks
import RankOneChecks
import StripChecks
import LiftFrameChecks
import ReadCutChecks

/-!
# Supplementary statements and proof-dependency checks

The principal connectivity proof can be compiled independently of
all files in this supplement. These examples use the main theorem.
-/
#check HaefligerThurston.Geometric.OrthoBar.answer
#check HaefligerThurston.Geometric.OrthoBar.extend
#check HaefligerThurston.Consequences.adjacent
#check HaefligerThurston.Consequences.relative
#check HaefligerThurston.Consequences.orbit_five
#check HaefligerThurston.Geometric.Above.range
#check IndependentTransport.answer
#check SmoothTransport.Prism.with_disjoint_balls

#print axioms HaefligerThurston.Consequences.orbit_five
#print axioms HaefligerThurston.Geometric.OrthoBar.answer
#print axioms HaefligerThurston.Geometric.OrthoBar.extend
#print axioms HaefligerThurston.Geometric.Above.range
#print axioms IndependentTransport.answer
#print axioms SmoothTransport.Prism.with_disjoint_balls

