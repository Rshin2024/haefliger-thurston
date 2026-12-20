import Orbit.BSubgroup
import Orbit.BTest
import Orbit.BDetect

/-! # Detection on all finite bar relations from countable column selection -/
noncomputable section
namespace HTOrbit

theorem gdetect_of_selection (d : Shape)
    (sel : ∀ (G : Type) [Group G] [Countable G], V.Selection G (G × I d × Ind d)) :
    GDetect d := by
  apply B.gdetect_of_profile
  intro G _ _ F flatG hc P
  obtain ⟨T⟩ := B.test_of_profile P (sel G)
  exact T.detect hc

#print axioms gdetect_of_selection

end HTOrbit

