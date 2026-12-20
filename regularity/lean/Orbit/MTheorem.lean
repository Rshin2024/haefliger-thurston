import Orbit.MVerified
import Orbit.MGroupRank
import Orbit.MPlainProof

/-!
# Integral and rational group homology of the compactly supported groups

These are the discrete groups. The commutation and support conditions on
the representatives are spelled out in the Mathlib-only statement.
-/
noncomputable section
namespace HTOrbit.M
open Cardinal Critical.Component

variable {d : Shape}

theorem subgroup_ranks (S : Subgroup (D d))
    (h₀ : component (E d) (d.d+1) ≤ S) (hs : S ≤ compactGroup d) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥S ℤ) d.n) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥S ℚ) d.n) = 2 ^ ℵ₀ :=
  ranks_of_family independent_family S h₀ hs

theorem compact_ranks (d : Shape) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥(compactGroup d) ℤ) d.n) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥(compactGroup d) ℚ) d.n) = 2 ^ ℵ₀ :=
  subgroup_ranks _ component_le le_rfl

theorem component_ranks (d : Shape) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥(component (E d) (d.d+1)) ℤ) d.n) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥(component (E d) (d.d+1)) ℚ) d.n) = 2 ^ ℵ₀ :=
  subgroup_ranks _ le_rfl component_le

#print axioms subgroup_ranks
#print axioms compact_ranks
#print axioms component_ranks

end HTOrbit.M

theorem OrbitTorus.answer : OrbitTorus.Statement :=
  OrbitTorus.answer_of_family (fun _ => HTOrbit.M.independent_family)

#print axioms OrbitTorus.answer
