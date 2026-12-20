import Range.GBoundary
import Mathlib.Topology.MetricSpace.Thickening

/-! # A single round cover with nearly scalar derivatives on the collar -/
noncomputable section
namespace HTRange.Geo
open FiniteTransport Metric Set

variable {n h r : ℕ} {K : Set (E n)}

private theorem uniform_bound (F : Field r h K) (hr : 1 ≤ r)
    (hK : IsCompact K) {U : Set (E n)} (hU : IsOpen U) (hk : K ⊆ U)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, ∀ x, dist x y < ε →
      x ∈ U ∧ ∀ t, ‖fderiv ℝ (F.f t) x - fderiv ℝ (F.f t) y‖ ≤ η := by
  obtain ⟨D,hD,hi,hd⟩ := exists_compact_between hK hU hk
  obtain ⟨δ,hδ,inc⟩ := hK.exists_thickening_subset_open isOpen_interior hi
  have hc : Continuous (fun z : Δ h × E n => fderiv ℝ (F.f z.1) z.2) :=
    (F.jets.lower hr).derivative.value
  obtain ⟨a,ha,close⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_univ.prod hD).uniformContinuousOn_of_continuous hc.continuousOn) η hη
  refine ⟨min δ a, lt_min hδ ha, ?_⟩
  intro y hy x hxy
  have hx : x ∈ D :=
    interior_subset (inc (mem_thickening_iff.mpr ⟨y,hy,(lt_min_iff.mp hxy).1⟩))
  refine ⟨hd hx, fun t => ?_⟩
  rw [← dist_eq_norm]
  exact (close (t,x) ⟨mem_univ _,hx⟩ (t,y) ⟨mem_univ _,interior_subset (hi hy)⟩
    (by simp only [Prod.dist_eq,dist_self,max_lt_iff]; exact ⟨ha,(lt_min_iff.mp hxy).2⟩)).le

/-- Each cover ball has one derivative sample that works for the entire collar. -/
theorem Field.collar [NeZero n] (F : Field r h K) (hr : 1 ≤ r)
    (hK : IsCompact K) (cov : Cover K) :
    ∃ (m : ℕ) (P : Pieces m K), Nonempty (Collar F P) := by
  obtain ⟨S,U,η,hS,hB,hU,hk,hη,inj,pos⟩ := F.boundary hr hK
  obtain ⟨ε,hε,good⟩ := uniform_bound F hr hK hU hk (half_pos hη)
  obtain ⟨m,c,R,hR,hd,hc,ha⟩ := cov ε hε
  choose a ka close using ha
  let P : Pieces m K := ⟨c,R,hR,hd,hc⟩
  let lam (t : Δ h) (i : Fin m) := max (3*η) ‖fderiv ℝ (F.f t) (a i)‖
  have agree (t) (ht : t ∈ S) (i : Fin m) :
      lam t i • ContinuousLinearMap.id ℝ (E n) = fderiv ℝ (F.f t) (a i) := by
    obtain ⟨l,hl,he⟩ := pos t ht (a i) (ka i)
    unfold lam
    rw [he,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ l),
      ContinuousLinearMap.norm_id, mul_one,max_eq_right (by linarith)]
  refine ⟨m,P,⟨⟨S,hS,hB,η/2,half_pos hη,lam,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i
    exact continuous_const.max (((F.jets.lower hr).derivative.value.comp
      (continuous_id.prodMk (continuous_const (y := a i)))).norm)
  · intro t i
    exact lt_of_lt_of_le (by linarith : 4 * (η / 2) < 3 * η) (le_max_left _ _)
  · intro t ht
    apply (inj t ht).mono
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨b,hb,he,_⟩ := close i x hi
    exact (good b hb x he).1
  · intro t ht i x hx
    obtain ⟨b,hb,he,hs⟩ := close i x hx
    rw [agree t ht i, ← F.flat t (a i) b hs]
    exact (good b hb x he).2 t
  · intro t ht x hx
    obtain ⟨l,hl,he⟩ := pos t ht x hx
    exact ⟨l,by linarith,he⟩

end HTRange.Geo
