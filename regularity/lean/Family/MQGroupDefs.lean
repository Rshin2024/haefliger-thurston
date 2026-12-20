import Family.MRelation
import Family.MManyDefs

/-! Rational torus classes in Mathlib's degree-two group homology. -/
noncomputable section
namespace HTFamily.Many
open M groupHomology

variable {d : ℕ}

abbrev coeffsQ (S : Subgroup (D d)) := Rep.trivial ℚ (↥S) ℚ
abbrev PlanarQ₂ (S : Subgroup (D d)) := ↥(groupHomology (coeffsQ S) 2)

variable {S : Subgroup (D d)}

def pairQ (f g : S) : (↥S × ↥S →₀ ℚ) :=
  Finsupp.single (f,g) 1 - Finsupp.single (g,f) 1

private lemma edgeQ (f g : S) :
    (d₂₁ (coeffsQ S)).hom (Finsupp.single (f,g) (1 : ℚ)) =
      Finsupp.single g 1 - Finsupp.single (f*g) 1 + Finsupp.single f 1 :=
  d₂₁_single (A := coeffsQ S) (f,g) (1:ℚ)

theorem pairQ_cycle {f g : S} (hc : f*g = g*f) : pairQ f g ∈ cycles₂ (coeffsQ S) := by
  change (d₂₁ (coeffsQ S)).hom (pairQ f g) = 0
  rw [pairQ, map_sub, edgeQ, edgeQ, hc]
  abel

def pairChainQ (f g : S) (hc : f*g = g*f) : cycles₂ (coeffsQ S) :=
  ⟨pairQ f g, pairQ_cycle hc⟩

def torusClassQ (f g : S) (hc : f*g = g*f) : PlanarQ₂ S :=
  (H2π (coeffsQ S)).hom (pairChainQ f g hc)

end HTFamily.Many
