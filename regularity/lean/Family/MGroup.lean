import Family.MDefs
import Family.GBounds
import Family.GControl
import FiniteCritical.ComponentStraight
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# The detected class in ordinary discrete integral group homology

Every proposed boundary in the compactly supported group has a finite
support and hence one joint bound on the diffeomorphisms and their inverses.
-/
noncomputable section
namespace HTFamily.M
open Equiv Metric Critical.Shift groupHomology

/-- No isotopy condition is imposed in this group. -/
def compactGroup (d : ℕ) : Subgroup (D d) where
  carrier := {f | ContDiff ℝ (d+1 : ℕ) (f : E d → E d) ∧ ContDiff ℝ (d+1 : ℕ) (f.symm : E d → E d) ∧
    ∃ R : ℝ, Supported (closedBall (0 : E d) R) f}
  one_mem' := ⟨contDiff_id,contDiff_id,1,Supported.one _⟩
  mul_mem' := by
    rintro f g ⟨hf,hf',R,hR⟩ ⟨hg,hg',S,hS⟩
    refine ⟨hf.comp hg,hg'.comp hf',max R S,?_⟩
    exact (hR.mono (closedBall_subset_closedBall (le_max_left _ _))).mul
      (hS.mono (closedBall_subset_closedBall (le_max_right _ _)))
  inv_mem' := by
    rintro f ⟨hf,hf',R,hR⟩
    exact ⟨hf',hf,R,hR.inv⟩

variable {d : ℕ}

abbrev coeffs (S : Subgroup (D d)) := Rep.trivial ℤ (↥S) ℤ
abbrev PlanarH₂ (S : Subgroup (D d)) := ↥(groupHomology (coeffs S) 2)

variable {S : Subgroup (D d)}
def pair (f g : S) : ((↥S) × (↥S) →₀ ℤ) :=
  Finsupp.single (f,g) 1 - Finsupp.single (g,f) 1

private lemma first_formula (f g : S) :
    (d₂₁ (coeffs S)).hom (Finsupp.single (f,g) (1 : ℤ)) =
      Finsupp.single g 1 - Finsupp.single (f*g) 1 + Finsupp.single f 1 :=
  d₂₁_single (A := coeffs S) (f,g) (1:ℤ)

private lemma second_formula (x : ↥S × ↥S × ↥S) :
    (d₃₂ (coeffs S)).hom (Finsupp.single x (1 : ℤ)) =
      Finsupp.single (x.2.1,x.2.2) 1 - Finsupp.single (x.1*x.2.1,x.2.2) 1 +
      Finsupp.single (x.1,x.2.1*x.2.2) 1 - Finsupp.single (x.1,x.2.1) 1 :=
  d₃₂_single (A := coeffs S) x (1:ℤ)

theorem pair_cycle {f g : S} (hc : f*g = g*f) : pair f g ∈ cycles₂ (coeffs S) := by
  change (d₂₁ (coeffs S)).hom (pair f g) = 0
  unfold pair
  rw [map_sub]
  rw [first_formula,first_formula,hc]
  abel

abbrev raw (S : Subgroup (D d)) (x : ↥S × ↥S) : D d × D d := (x.1.val,x.2.val)

lemma project_bd (w : (↥S × ↥S × ↥S) →₀ ℤ) :
    Finsupp.mapDomain (raw S) ((d₃₂ (coeffs S)).hom w) =
      ∑ i ∈ w.support, w i • bd i.1.val i.2.1.val i.2.2.val := by
  have ew : w = ∑ i ∈ w.support, w i • Finsupp.single i (1:ℤ) := by
    simp [Finsupp.smul_single]
    exact (Finsupp.sum_single w).symm
  conv_lhs => rw [ew, map_sum, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,Finsupp.mapDomain_smul]
  rw [second_formula]
  simp only [Finsupp.mapDomain_add,
    Finsupp.mapDomain_sub, Finsupp.mapDomain_single, raw, bd, edge]
  rfl

def pairChain (f g : S) (hc : f*g = g*f) : cycles₂ (coeffs S) :=
  ⟨pair f g,pair_cycle hc⟩

/-- The class in Mathlib's integral group homology. -/
def torusClass (f g : S) (hc : f*g = g*f) : PlanarH₂ S :=
  (H2π (coeffs S)).hom (pairChain f g hc)

theorem has_ctrl {f : D d} (h : f ∈ compactGroup d) : ∃ C, ctrl C f :=
  G.has_ctrl f h.2.2 h.1 h.2.1

theorem component_le : Critical.Component.component (E d) (d+1) ≤ compactGroup d := by
  intro f hf
  let g : Critical.Component.component (E d) (d+1) := ⟨f,hf⟩
  exact ⟨(Critical.Component.component_regular g).1,
    (Critical.Component.component_regular g).2,Critical.Component.component_support g⟩

theorem mem_compact {a : ℝ} {f : D d} (h : Critical.Small (d+1) 1 a f) :
    f ∈ compactGroup d :=
  ⟨h.regular,h.back,1,h.supp⟩

end HTFamily.M
