import PlaceSweep

/-!
# Independence from the auxiliary compact cutoff

The graph away from the diagonal is precisely the union of the moved
graphs of the individual slots in physical coordinates. This avoids
having to compare the auxiliary cutoffs beyond the working rectangle.
-/

noncomputable section
namespace HaefligerThurston.Placement.Plan
open Rapid Metric Real

variable {I S D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {B : Plan I S} {K : ℝ}

def point (B : Plan I S) (i : I) (z : Space D P) : Space D P :=
  (shift (B.L (B.owner i)) (B.D (B.owner i)) (B.q i) z.1,
    exp (-(B.L (B.owner i)+B.D (B.owner i))) • z.2.1,z.2.2)

def Graph (B : Plan I S) (x : I → Diff (Space D P)) (y : S → Diff (Space D P)) :=
  ∀ (o : S) (p q : Space D P), p ≠ q →
    (act (y o) p = q ↔ ∃ i, B.owner i = o ∧
      ∃ z : Space D P, B.point i z = p ∧ B.point i (act (x i) z) = q)

lemma Graph.unique {x : I → Diff (Space D P)} {y z : S → Diff (Space D P)}
    (h : B.Graph x y) (k : B.Graph x z) : y = z := by
  funext o
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=Space D P)
  intro p
  change act (y o) p = act (z o) p
  by_cases e : p = act (y o) p
  · by_cases f : p = act (z o) p
    · exact e.symm.trans f
    · exact (h _ _ _ f).mpr ((k _ _ _ f).mp rfl)
  · exact ((k _ _ _ e).mpr ((h _ _ _ e).mp rfl)).symm

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

lemma point_chart {i : I} {z : Space D P} (hz : z ∈ window D P K (B.radius i)) :
    B.point i z = chart D P K (B.L (B.owner i)) (B.D (B.owner i)) (B.q i) z :=
  (chart_formula _ (B.middle _) (B.positions.1 _) (B.small i) hz).symm

lemma gather_point (hK : 1 ≤ K) (x : B.source D P K) (i : I) {z : Space D P}
    (hz : z ∈ window D P K (B.radius i)) :
    act (B.gather hK x (B.owner i)) (B.point i z) = B.point i (act (x.val i) z) := by
  rw [point_chart hz,point_chart ((x.property.2 i).mapsTo hz)]
  exact B.gather_on hK x i hz

theorem gather_graph (hK : 1 ≤ K) (x : B.source D P K) : B.Graph x.val (B.gather hK x) := by
  intro o p q hp
  constructor
  · intro e
    have hm : act (B.gather hK x o) p ≠ p := fun a => hp (a.symm.trans e)
    obtain ⟨i,rfl,_,z,hz,rfl⟩ := gather_moved hK x o p hm
    have he := point_chart (B:=B) (i:=i) hz
    exact ⟨i,rfl,z,he,(gather_point hK x i hz).symm.trans
      ((congrArg (act (B.gather hK x (B.owner i))) he).trans e)⟩
  · rintro ⟨i,rfl,z,rfl,rfl⟩
    apply gather_point
    by_contra h
    exact hp (congrArg (B.point i) ((x.property.2 i) z h).symm)

theorem gather_independent {M : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (x : B.source D P K) (y : B.source D P M) (e : x.val = y.val) :
    B.gather hK x = B.gather hM y :=
  (gather_graph hK x).unique (by rw [e];exact gather_graph hM y)

end HaefligerThurston.Placement.Plan
