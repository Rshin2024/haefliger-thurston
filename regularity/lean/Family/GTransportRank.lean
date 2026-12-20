import Family.GManyCycles
import Family.GTransportCard
import Family.MCard
import Disproof.AManyHomology
import Disproof.AQHomology

/-! # Integral and rational transport homology from independent torus classes -/
noncomputable section
namespace HTFamily.G
open Cardinal Critical.Component
variable {d : ℕ} [NeZero d]

theorem plots_rank (h : Many.IndependentFamily d) :
    Module.rank ℤ ↥((source (E d) (d+1)).homology
      (ModuleCat.of ℤ ℤ) 2) = 2 ^ ℵ₀ :=
  M.rank_continuum (M.simplicial_homology_card ℤ (plots d) (plots_card d 2))
    (HTNegative.Many.independent_classes (plots d) (plots_many_cycles h))

theorem joint_rank (h : Many.IndependentFamily d) :
    Module.rank ℤ ↥((@FiniteTransport.simplicial (reg d) (2*d)).homology
      (ModuleCat.of ℤ ℤ) 2) = 2 ^ ℵ₀ :=
  M.rank_continuum (M.simplicial_homology_card ℤ (joint d) (joint_card d 2))
    (HTNegative.Many.independent_classes (joint d) (joint_many_cycles h))

theorem plots_rank_Q (h : Many.IndependentFamily d) :
    Module.rank ℚ ↥((source (E d) (d+1)).homology
      (ModuleCat.of ℚ ℚ) 2) = 2 ^ ℵ₀ :=
  M.rank_continuum (M.simplicial_homology_card ℚ (plots d) (plots_card d 2))
    (HTNegative.Many.q_independent_classes (plots d) (plots_many_cycles h))

theorem joint_rank_Q (h : Many.IndependentFamily d) :
    Module.rank ℚ ↥((@FiniteTransport.simplicial (reg d) (2*d)).homology
      (ModuleCat.of ℚ ℚ) 2) = 2 ^ ℵ₀ :=
  M.rank_continuum (M.simplicial_homology_card ℚ (joint d) (joint_card d 2))
    (HTNegative.Many.q_independent_classes (joint d) (joint_many_cycles h))

end HTFamily.G
