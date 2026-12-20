import Family.MMany
import Family.MGroupRank
import Family.ADetect

/-!
# Degree-two obstruction from test diffeomorphisms in dimension 2d

For regularity d+1, only the construction of the test family remains
as an input. The support and norm assumptions hold on the closed unit ball.
-/
noncomputable section
namespace HTFamily.M
open Cardinal Critical.Component
variable {d : ℕ} [NeZero d]

theorem many_of_generator (gen : Generator d) : Many.IndependentFamily d :=
  many_commuting gen gdetect

theorem strong_of_generator (gen : Generator d) : Strong d :=
  strong gen gdetect

theorem ranks_of_generator (gen : Generator d) (S : Subgroup (D d))
    (h₀ : component (E d) (d+1) ≤ S) (hs : S ≤ compactGroup d) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥S ℤ) 2) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥S ℚ) 2) = 2 ^ ℵ₀ :=
  ranks_of_family (many_of_generator gen) S h₀ hs

#print axioms ranks_of_generator
#print axioms strong_of_generator

end HTFamily.M
