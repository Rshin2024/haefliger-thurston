import Pair.MVerified
import Pair.MGroupRank
import Pair.MPlainProof

/-!
# Integral and rational group homology of the compactly supported groups

These are the discrete groups. The commutation and support conditions on
the representatives are spelled out in the Mathlib-only statement.
-/
noncomputable section
namespace HTPair.M
open Cardinal Critical.Component

variable {d : Shape}

theorem subgroup_ranks (S : Subgroup (D d))
    (h₀ : component (E d) (d.d+1) ≤ S) (hs : S ≤ compactGroup d) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥S ℤ) 2) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥S ℚ) 2) = 2 ^ ℵ₀ :=
  ranks_of_family independent_family S h₀ hs

theorem compact_ranks (d : Shape) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥(compactGroup d) ℤ) 2) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥(compactGroup d) ℚ) 2) = 2 ^ ℵ₀ :=
  subgroup_ranks _ component_le le_rfl

theorem component_ranks (d : Shape) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥(component (E d) (d.d+1)) ℤ) 2) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥(component (E d) (d.d+1)) ℚ) 2) = 2 ^ ℵ₀ :=
  subgroup_ranks _ le_rfl component_le

#print axioms subgroup_ranks
#print axioms compact_ranks
#print axioms component_ranks

end HTPair.M

theorem PairTorus.answer : PairTorus.Statement :=
  PairTorus.answer_of_family (fun _ => HTPair.M.independent_family)

#print axioms PairTorus.answer
