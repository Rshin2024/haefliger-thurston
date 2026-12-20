import Family.AValues
import Family.CSignal

/-! Detection of the chosen disjoint pair, unaffected by fixed backgrounds
and uniformly vanishing perturbations. -/
namespace HTFamily

theorem gdetect {d : ℕ} [NeZero d] : GDetect d :=
  A.detect_of_good uniformD.good

end HTFamily
