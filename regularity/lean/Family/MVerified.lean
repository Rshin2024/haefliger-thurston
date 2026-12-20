import Family.MMain
import Family.WGenerator

/-!
# Integral and rational degree-two group homology in all dimensions 2d

For regularity d+1, both groups have exact rank continuum. Commuting
representatives can be chosen in any prescribed neighborhood of the
identity with support in the closed unit ball.
-/

noncomputable section
namespace HTFamily.M
open Cardinal Critical.Component

variable {d : ℕ} [NeZero d]

theorem independent_family : Many.IndependentFamily d := many_of_generator generator

theorem strong_family : Strong d := strong_of_generator generator

theorem subgroup_rank (S : Subgroup (D d))
    (h₀ : component (E d) (d+1) ≤ S) (hs : S ≤ compactGroup d) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥S ℤ) 2) = 2 ^ ℵ₀ :=
  (ranks_of_generator generator S h₀ hs).1

theorem subgroup_rank_Q (S : Subgroup (D d))
    (h₀ : component (E d) (d+1) ≤ S) (hs : S ≤ compactGroup d) :
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥S ℚ) 2) = 2 ^ ℵ₀ :=
  (ranks_of_generator generator S h₀ hs).2

theorem compact_rank :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥(compactGroup d) ℤ) 2) = 2 ^ ℵ₀ :=
  subgroup_rank _ component_le le_rfl

theorem compact_rank_Q :
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥(compactGroup d) ℚ) 2) = 2 ^ ℵ₀ :=
  subgroup_rank_Q _ component_le le_rfl

theorem component_rank :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥(component (E d) (d+1)) ℤ) 2) = 2 ^ ℵ₀ :=
  subgroup_rank _ le_rfl component_le

theorem component_rank_Q :
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥(component (E d) (d+1)) ℚ) 2) = 2 ^ ℵ₀ :=
  subgroup_rank_Q _ le_rfl component_le

theorem independent_tori (S : Subgroup (D d))
    (h₀ : component (E d) (d+1) ≤ S) (hs : S ≤ compactGroup d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (ε : ℝ) (F G : (ℕ → Bool) → S) (hc : ∀ b, F b * G b = G b * F b),
      0 < ε ∧ ε < δ ∧
      (∀ b, Critical.Small (d+1) 1 ε (F b).val ∧ Critical.Small (d+1) 1 ε (G b).val ∧
        ∀ x, (F b).val x = x ∨ (G b).val x = x) ∧
      LinearIndependent ℤ (fun b => torusClass (F b) (G b) (hc b)) ∧
      LinearIndependent ℚ (fun b => Many.torusClassQ (F b) (G b) (hc b)) :=
  simultaneous_tori independent_family S h₀ hs δ hδ

#print axioms independent_family
#print axioms strong_family
#print axioms subgroup_rank
#print axioms subgroup_rank_Q
#print axioms compact_rank
#print axioms compact_rank_Q
#print axioms component_rank
#print axioms component_rank_Q
#print axioms independent_tori

end HTFamily.M
