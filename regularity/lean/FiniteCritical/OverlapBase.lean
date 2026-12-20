import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Algebra.BigOperators.Fin

/-!
# Enlarging the exceptional set and comparing the depths

Geometry used by (19) in Perfectness.tex.  All margins are measured at the
unmoved argument, before the earlier conjugated fragments act.
-/

noncomputable section
namespace Critical.Overlap

open Set Metric
open scoped NNReal

variable {J X : Type*}

def enlarge (g : J → X ≃ X) (E : Set X) : Set X :=
  ⋃ i, ⋃ k, ((g k).symm ∘ (g i)) ⁻¹' E

theorem mem_enlarge_iff {g : J → X ≃ X} {E : Set X} {y : X} :
    y ∈ enlarge g E ↔ ∃ i k, (g k).symm (g i y) ∈ E := by
  simp only [enlarge, mem_iUnion, mem_preimage, Function.comp_apply]

theorem enlarge_eq_images (g : J → X ≃ X) (E : Set X) :
    enlarge g E = ⋃ i, ⋃ k, (g i).symm '' (g k '' E) := by
  ext x
  simp only [mem_enlarge_iff, mem_iUnion, Equiv.image_eq_preimage_symm,
    mem_preimage, Equiv.symm_symm]

theorem subset_enlarge [Nonempty J] (g : J → X ≃ X) (E : Set X) :
    E ⊆ enlarge g E := by
  obtain ⟨i⟩ := ‹Nonempty J›
  intro x h
  exact mem_enlarge_iff.mpr ⟨i, i, by simpa⟩

theorem transported_subset {g : J → X ≃ X} {E : Set X} (i k : J) :
    (g i).symm '' (g k '' E) ⊆ enlarge g E := by
  rw [enlarge_eq_images]
  exact subset_iUnion_of_subset i (subset_iUnion_of_subset k Subset.rfl)

theorem image_subset_enlarge {g : J → X ≃ X} {E : Set X}
    (hi : ∃ i, g i = Equiv.refl X) (k : J) : g k '' E ⊆ enlarge g E := by
  obtain ⟨i, hi⟩ := hi
  have h := transported_subset (g := g) (E := E) i k
  simpa [hi] using h

section Topology
variable [TopologicalSpace X]

theorem isOpen_enlarge {g : J → X ≃ X} {E : Set X} (hE : IsOpen E)
    (hf : ∀ i, Continuous (g i)) (hb : ∀ i, Continuous (g i).symm) :
    IsOpen (enlarge g E) := by
  exact isOpen_iUnion fun i => isOpen_iUnion fun k =>
    hE.preimage ((hb k).comp (hf i))

end Topology

section Geometry
variable [MetricSpace X] {E O : Set X} {g : J → X ≃ X} {L : ℝ}

def depth (E : Set X) (x : X) := infDist x Eᶜ

lemma depth_nonneg (E : Set X) (x : X) : 0 ≤ depth E x := infDist_nonneg

lemma depth_zero {x : X} (h : x ∉ E) : depth E x = 0 := infDist_zero_of_mem h

lemma depth_mono (h : E ⊆ O) (hne : Oᶜ.Nonempty) (x : X) :
    depth E x ≤ depth O x := infDist_le_infDist_of_subset (compl_subset_compl.mpr h) hne

lemma depth_step (E : Set X) (x y : X) :
    depth E x ≤ depth E y + dist x y := infDist_le_infDist_add_dist

/-- Real Lipschitz estimates kept in ordinary distance, as used for the induction. -/
structure BiLip (g : J → X ≃ X) (L : ℝ) : Prop where
  pos : 0 < L
  fwd : ∀ i x y, dist (g i x) (g i y) ≤ L * dist x y
  rev : ∀ i x y, dist ((g i).symm x) ((g i).symm y) ≤ L * dist x y

lemma BiLip.isOpen (h : BiLip g L) (hE : IsOpen E) : IsOpen (enlarge g E) := by
  let c : ℝ≥0 := ⟨L, h.pos.le⟩
  exact isOpen_enlarge hE
    (fun i => (LipschitzWith.of_dist_le_mul (K := c) (h.fwd i)).continuous)
    (fun i => (LipschitzWith.of_dist_le_mul (K := c) (h.rev i)).continuous)

/-- A common bound on displacement is sufficient for the support enlargement.
Only the forward bound is needed because the maps are bijective. -/
theorem enlarge_subset_closedBall {z : X} {a b : ℝ}
    (hE : E ⊆ closedBall z a) (h : ∀ i x, dist (g i x) x ≤ b) :
    enlarge g E ⊆ closedBall z (a + 2*b) := by
  intro x hx
  obtain ⟨i,k,hx⟩ := mem_enlarge_iff.mp hx
  let y := (g k).symm (g i x)
  have ha : dist y z ≤ a := mem_closedBall.mp (hE hx)
  have hb : dist (g i x) y ≤ b := by simpa [y] using h k y
  have hc : dist x (g i x) ≤ b := (dist_comm ..).le.trans (h i x)
  exact mem_closedBall.mpr (by linarith [dist_triangle x (g i x) z, dist_triangle (g i x) y z])

theorem enlarge_unit {z : X} (hE : E ⊆ closedBall z (5/8))
    (h : ∀ i x, dist (g i x) x ≤ 1/32) :
    enlarge g E ⊆ closedBall z 1 :=
  (enlarge_subset_closedBall hE h).trans (closedBall_subset_closedBall (by norm_num))

/-- The inverse image of every other exceptional set contributes to the margin. -/
lemma BiLip.margin (h : BiLip g L) (hne : (enlarge g E)ᶜ.Nonempty)
    (x : X) (i k : J) :
    depth E ((g k).symm x) ≤ L^2 * depth (enlarge g E) ((g i).symm x) := by
  rw [mul_comm, ← div_le_iff₀ (pow_pos h.pos 2)]
  apply (le_infDist hne).mpr
  intro z hz
  have hnot : (g k).symm (g i z) ∉ E := fun e => hz (mem_enlarge_iff.mpr ⟨i,k,e⟩)
  apply (div_le_iff₀ (pow_pos h.pos 2)).mpr
  calc
    _ ≤ dist ((g k).symm x) ((g k).symm (g i z)) := infDist_le_dist_of_mem hnot
    _ ≤ L * dist x (g i z) := h.rev _ _ _
    _ ≤ L * (L * dist ((g i).symm x) z) := by
      apply mul_le_mul_of_nonneg_left _ h.pos.le
      simpa using h.fwd i ((g i).symm x) z
    _ = _ := by ring

variable [Fintype J] [Nonempty J]

def radius (g : J → X ≃ X) (E : Set X) (x : X) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => depth E ((g i).symm x))

lemma depth_le_radius (g : J → X ≃ X) (E : Set X) (x : X) (i : J) :
    depth E ((g i).symm x) ≤ radius g E x :=
  Finset.le_sup' (fun i => depth E ((g i).symm x)) (Finset.mem_univ i)

lemma radius_nonneg (g : J → X ≃ X) (E : Set X) (x : X) :
    0 ≤ radius g E x := by
  obtain ⟨i⟩ := ‹Nonempty J›
  exact (depth_nonneg _ _).trans (depth_le_radius g E x i)

lemma radius_le (g : J → X ≃ X) {D : ℝ} (h : ∀ y, depth E y ≤ D) (x : X) :
    radius g E x ≤ D := Finset.sup'_le _ _ (fun _ _ => h _)

lemma BiLip.radius_margin (h : BiLip g L) (hne : (enlarge g E)ᶜ.Nonempty)
    (x : X) (i : J) :
    radius g E x ≤ L^2 * depth (enlarge g E) ((g i).symm x) :=
  Finset.sup'_le _ _ (fun k _ => h.margin hne x i k)

end Geometry

section Normed
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] {E : Set X}

theorem unit_compl_nonempty (hE : E ⊆ closedBall (0:X) 1) : Eᶜ.Nonempty := by
  obtain ⟨z,hz⟩ := exists_norm_eq X (by norm_num : (0:ℝ) ≤ 2)
  exact ⟨z,fun h => by have := mem_closedBall.mp (hE h); rw [dist_zero_right, hz] at this; linarith⟩

theorem depth_unit_le (hE : E ⊆ closedBall (0:X) 1) (x : X) : depth E x ≤ 3 := by
  by_cases e : x ∈ E
  · obtain ⟨z,hz⟩ := exists_norm_eq X (by norm_num : (0:ℝ) ≤ 2)
    have hn : z ∈ Eᶜ := fun h => by
      have := mem_closedBall.mp (hE h)
      rw [dist_zero_right,hz] at this
      linarith
    have hu : dist z 0 = 2 := by simpa
    have hv : dist x 0 ≤ 1 := mem_closedBall.mp (hE e)
    exact (infDist_le_dist_of_mem hn).trans (by linarith [dist_triangle x 0 z,dist_comm z 0])
  rw [depth_zero e]
  norm_num

end Normed
end Critical.Overlap

