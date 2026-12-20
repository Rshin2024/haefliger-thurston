import FactorMesh
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The compact convex fixed point theorem

We prove the simplex cover principle by mod-two subdivision. In a Hausdorff
locally convex real space this implies the compact convex fixed point theorem
by a finite cover by translates of a convex neighborhood of zero.
-/

noncomputable section
namespace HaefligerThurston.Factor
open Set Metric
open scoped Topology

section Simplex
open Parity
variable {I : Type*} [Fintype I]

/-- A Sperner coloring has arbitrarily small fully colored simplices. -/
theorem small_full (color : (I → ℝ) → I)
    (hc : ∀ w ∈ stdSimplex ℝ I, w (color w) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : List (I → ℝ), (∀ i, i ∈ q.map color) ∧
      (∀ x ∈ q, x ∈ stdSimplex ℝ I) ∧ ∀ x ∈ q, ∀ y ∈ q, dist x y < ε := by
  classical
  let v : I → I → ℝ := fun i : I => Pi.single i (1 : ℝ)
  let K := fun t : List I => {w : I → ℝ | w ∈ stdSimplex ℝ I ∧ ∀ i, i ∉ t → w i = 0}
  have hconv : ∀ t, Convex ℝ (K t) := by
    intro t x hx y hy a b ha hb hab
    refine ⟨convex_stdSimplex ℝ I hx.1 hy.1 ha hb hab, ?_⟩
    intro i hi
    simp [hx.2 i hi, hy.2 i hi]
  let F : Faces center color v := {
    good := fun t x => x ∈ K t
    vertex := by
      intro t i hi
      refine ⟨single_mem_stdSimplex ℝ i, ?_⟩
      intro j hj
      have hji : j ≠ i := fun he => hj (he.symm ▸ hi)
      simp [v, hji]
    center := fun t => center_mem (hconv t)
    boundary := by
      intro t w hw
      by_contra hn
      exact hc w hw.1 (hw.2 _ hn)
  }
  let t := (Finset.univ : Finset I).toList
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (ratio_lt_one t.length)
  have hv : ∀ x ∈ t.map v, x ∈ stdSimplex ℝ I := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact single_mem_stdSimplex ℝ i
  have hd : Mesh (t.map v) 1 := fun _ hx _ hy =>
    (Metric.dist_le_diam_of_mem (bounded_stdSimplex I) (hv _ hx) (hv _ hy)).trans
      diam_stdSimplex_le
  obtain ⟨q, hq, hdq, hkq⟩ := refine_mesh (convex_stdSimplex ℝ I) hv
    (by simp) zero_le_one hd (F.refine_full t (Finset.nodup_toList _) m)
  refine ⟨q, fun i => full_support color hq (by simp [t]), hkq, ?_⟩
  rw [mul_one] at hdq
  exact fun _ hx _ hy => (hdq _ hx _ hy).trans_lt hm

/-- For an open cover indexed by the vertices of a simplex there is a
point belonging to every open set indexed by its positive coordinates. -/
theorem simplex_cover [Nonempty I] (U : I → Set (stdSimplex ℝ I))
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ w, ∃ i, w ∈ U i) :
    ∃ w : stdSimplex ℝ I, ∀ i, w.val i ≠ 0 → w ∈ U i := by
  classical
  by_contra! hn
  choose c hc₁ hc₂ using hn
  let color := fun w : I → ℝ => if h : w ∈ stdSimplex ℝ I then c ⟨w,h⟩
    else Classical.arbitrary I
  have hcol : ∀ w ∈ stdSimplex ℝ I, w (color w) ≠ 0 := by
    intro w hw
    simp only [color, dite_eq_left hw]
    exact hc₁ ⟨w,hw⟩
  obtain ⟨ε, hε, hsub⟩ := lebesgue_number_lemma_of_metric
      (isCompact_univ (X := stdSimplex ℝ I)) ho (fun w _ => mem_iUnion.mpr (hc w))
  obtain ⟨q, hall, hq, hd⟩ := small_full color hcol hε
  obtain ⟨x, hx, _⟩ := List.mem_map.mp (hall (Classical.arbitrary I))
  obtain ⟨i, hi⟩ := hsub ⟨x, hq x hx⟩ (mem_univ _)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hall i)
  have hmem : (⟨y, hq y hy⟩ : stdSimplex ℝ I) ∈ U (color y) :=
    hi (show dist y x < ε from hd y hy x hx)
  simp only [color, dite_eq_left (hq y hy)] at hmem
  exact hc₂ _ hmem

end Simplex

section FixedPoint
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  {K : Set E} {T : E → E}

/-- The finite-dimensional approximation step needs only a convex open
neighborhood of zero. -/
theorem approx_fixed (hne : K.Nonempty) (hK : IsCompact K) (hc : Convex ℝ K)
    (hT : ContinuousOn T K) (hm : MapsTo T K K)
    {U : Set E} (hz : (0:E) ∈ U) (ho : IsOpen U) (hu : Convex ℝ U) :
    ∃ x ∈ K, T x - x ∈ U := by
  classical
  let W := fun z : E => {x : E | x-z ∈ U}
  have hw : ∀ z ∈ K, IsOpen (W z) := fun z _ =>
    ho.preimage (continuous_id.sub (continuous_const (y := z)))
  have hs : K ⊆ ⋃ z ∈ K, W z := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨x, hx, show x - x ∈ U by rwa [sub_self]⟩
  obtain ⟨A, ha, hfin, hcover⟩ := hK.elim_finite_subcover_image hw hs
  let : Fintype A := hfin.fintype
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i₀, hi₀, _⟩ := mem_iUnion₂.mp (hcover hx₀)
  let : Nonempty A := ⟨⟨i₀,hi₀⟩⟩
  let P := fun w : stdSimplex ℝ A => ∑ i : A, w.val i • (i : E)
  have hp : ∀ w, P w ∈ K := fun w =>
    hc.sum_mem (fun i _ => w.property.1 i) w.property.2 (fun i _ => ha i.property)
  have hpc : Continuous P := by
    unfold P
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)
  have htp : Continuous (T ∘ P) := hT.comp_continuous hpc hp
  let V := fun i : A => (T ∘ P) ⁻¹' W i
  have hvo : ∀ i, IsOpen (V i) := fun i => (hw _ (ha i.property)).preimage htp
  have hvc : ∀ w, ∃ i, w ∈ V i := by
    intro w
    obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.mp (hcover (hm (hp w)))
    exact ⟨⟨i,hi⟩, hmem⟩
  obtain ⟨w, hwv⟩ := simplex_cover V hvo hvc
  refine ⟨P w, hp w, ?_⟩
  let z := fun i : A => if w.val i = 0 then (0:E) else T (P w) - i
  have hz' : ∀ i ∈ Finset.univ, z i ∈ U := by
    intro i _
    unfold z
    split
    · exact hz
    next h => exact hwv i h
  have hh := hu.sum_mem (fun i _ => w.property.1 i) w.property.2 hz'
  have he : (∑ i, w.val i • z i) = T (P w) - P w := by
    calc
      _ = ∑ i : A, w.val i • (T (P w) - i) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : w.val i = 0 <;> simp [z, h]
      _ = _ := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
          w.property.2, one_smul]
        rfl
  rwa [he] at hh

/-- Schauder–Tychonoff for a nonempty compact convex subset of a Hausdorff
locally convex real vector space. -/
theorem schauder [T2Space E] [LocallyConvexSpace ℝ E]
    (hne : K.Nonempty) (hK : IsCompact K) (hc : Convex ℝ K)
    (hT : ContinuousOn T K) (hm : MapsTo T K K) :
    ∃ x ∈ K, T x = x := by
  by_contra! hn
  let S := (fun x => T x - x) '' K
  have hS : IsCompact S := hK.image_of_continuousOn (hT.sub continuousOn_id)
  have hz : (0:E) ∈ Sᶜ := by
    rintro ⟨x, hx, he⟩
    exact hn x hx (sub_eq_zero.mp he)
  obtain ⟨U, ⟨hu₀, huo, huc⟩, hs⟩ :=
    (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.mp
      (hS.isClosed.isOpen_compl.mem_nhds hz)
  obtain ⟨x, hx, hmem⟩ := approx_fixed hne hK hc hT hm hu₀ huo huc
  exact hs hmem ⟨x, hx, rfl⟩

end FixedPoint
end HaefligerThurston.Factor
