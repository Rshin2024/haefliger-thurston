import Family.MManyDense
import Family.MStrong

/-! From the wave experiment and the detecting cocycle to ordinary cycles. -/
noncomputable section
namespace HTFamily
variable {d : ℕ} [NeZero d]

theorem many_commuting (gen : Generator d) (det : GDetect d) :
    Many.IndependentFamily d :=
  Many.independent_family gen det

theorem M.strong (gen : Generator d) (det : GDetect d) : M.Strong d :=
  M.strong_of_family (many_commuting gen det)

theorem M.conclusion (gen : Generator d) (det : GDetect d) : M.Conclusion d :=
  M.conclusion_of_strong (M.strong gen det)

#print axioms many_commuting
#print axioms M.strong

end HTFamily
