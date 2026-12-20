import PlaceWindowMove

/-!
# Simultaneous transport on the packed maps

Only occupied slots need partners. The argument uses the forward rule
at moved source points and its inverse at moved destination points.
All other points are fixed on both sides.
-/

noncomputable section
namespace HaefligerThurston.Placement.Plan
open Rapid Set Metric

variable {I S D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {K h : ℝ} {B : Plan I S}
  {x y : B.source D P K}

def Partners (x y : B.source D P K) (h : ℝ) :=
  ∀ i, x.val i ≠ 1 → ∃ j, B.owner i = B.owner j ∧ B.q j - B.q i = h ∧
    B.radius i = B.radius j ∧ x.val i = y.val j

omit [NormedSpace ℝ D] [NormedSpace ℝ P] in
lemma window_small {z : Space D P} (i : I) (hz : z ∈ window D P K (B.radius i)) :
    z ∈ window D P K (1/2) :=
  ⟨closedBall_subset_closedBall (B.small i) hz.1,hz.2⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

lemma gather_moved (hK : 1 ≤ K) (x : B.source D P K) (o : S) (p : Space D P)
    (hp : act (B.gather hK x o) p ≠ p) :
    ∃ i, B.owner i = o ∧ x.val i ≠ 1 ∧ ∃ z ∈ window D P K (B.radius i),
      p = chart D P K (B.L o) (B.D o) (B.q i) z := by
  have k := (B.collection hK x).2
  have e : ∃ i, B.owner i = o ∧ p ∈ B.tile D P K i := by
    by_contra hn
    exact hp (k.outside _ _ (fun i u v => hn ⟨i,u,v⟩))
  obtain ⟨i,rfl,hi⟩ := e
  have hm : act (B.image K x.val i) p ≠ p := fun he => hp ((k.chart i p hi).trans he)
  refine ⟨i,rfl,?_,?_⟩
  · intro hx
    apply hm
    rw [image,hx,map_one]
    rfl
  · let J := chart D P K (B.L (B.owner i)) (B.D (B.owner i)) (B.q i)
    have hb : p ∈ J '' window D P K (B.radius i) := by
      by_contra hn
      exact hm (transformed_support _ _ _ _ (x.property.2 i) (mapsTo_image J _) p hn)
    obtain ⟨z,hz,e⟩ := hb
    exact ⟨z,hz,e.symm⟩

lemma transport_at (hK : 1 ≤ K) (e : Partners x y h) {o : S}
    {g : Diff (Space D P)} (hg : Carries K (B.L o) (B.D o) h g) (p : Space D P)
    (hp : act (B.gather hK x o) p ≠ p) :
    g • act (B.gather hK x o) p = act (B.gather hK y o) (g • p) := by
  obtain ⟨i,rfl,hi,z,hz,rfl⟩ := gather_moved hK x o p hp
  obtain ⟨j,ho,hq,hr,he⟩ := e i hi
  have f := hg _ _ (B.positions.1 i) (B.positions.1 j) hq
  have hk : act (x.val i) z ∈ window D P K (B.radius i) := (x.property.2 i).mapsTo hz
  rw [B.gather_on hK x i hz,f z (window_small i hz),f _ (window_small i hk),he,ho,
    B.gather_on hK y j (hr ▸ hz)]

theorem transport (hK : 1 ≤ K) (e : Partners x y h) (f : Partners y x (-h)) {o : S}
    {g : Diff (Space D P)} (hg : Carries K (B.L o) (B.D o) h g) :
    g * B.gather hK x o * g⁻¹ = B.gather hK y o := by
  suffices he : g * B.gather hK x o = B.gather hK y o * g by rw [he,mul_inv_cancel_right]
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=Space D P)
  intro p
  rw [mul_smul,mul_smul]
  by_cases hx : act (B.gather hK x o) p = p
  · by_cases hy : act (B.gather hK y o) (g • p) = g • p
    · exact (congrArg (g • ·) hx).trans hy.symm
    · have h' : Carries K (B.L o) (B.D o) (-h) g⁻¹ :=
        Carries.reverse (by rwa [neg_neg])
      have he := transport_at hK f h' _ hy
      rw [inv_smul_smul] at he
      exact (congrArg (g • ·) he.symm).trans (smul_inv_smul _ _)
  · exact transport_at hK e hg p hx

end HaefligerThurston.Placement.Plan
