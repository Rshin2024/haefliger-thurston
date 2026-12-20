import Range.GLocal
import Range.GMargin
import Range.PFlagFinite

/-! # Uniform spatial margins and parameter motion over all strict flags -/
noncomputable section
namespace HTRange.Geo
open Filter FiniteTransport Set
open scoped Topology

variable {p n r B : ℕ} {D : ArrowData p n r B} {W : Shape p B → Set (Set (E n))}

/-- The sigma type keeps the dimension attached to each flag.
An extra upper bound also covers the case of no flags. -/
private theorem common_radius (a : ∀ h, Flag p B h → ℝ) (ha : ∀ h α, 0 < a h α)
    (b : ℝ) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < b ∧ ∀ h, h ≤ p → ∀ α : Flag p B h, ε < a h α := by
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ u : Σ h : Fin (p+1), Flag p B h.val,
      ε < a u.1.val u.2 :=
    eventually_all.mpr fun u => eventually_lt_nhds (ha _ u.2)
  have hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < b ∧
      ∀ u : Σ h : Fin (p+1), Flag p B h.val, ε < a u.1.val u.2 :=
    ((eventually_lt_nhds hb).and hall).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,⟨he,hu⟩,hpos⟩ := (hs.and self_mem_nhdsWithin).exists
  exact ⟨ε,hpos,he,fun h hh α => hu ⟨⟨h,Nat.lt_succ_of_le hh⟩,α⟩⟩

/-- One inner radius works for every flag, parameter and atom. -/
theorem Coherent.margins (C : Coherent D p)
    (A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ())) (hr : 1 ≤ r)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∀ h, h ≤ p → ∀ α : Flag p B h, ∀ t : Δ h,
      ∃ V : A.ι α.first → Set (E n), (∀ i, BallUnion r (V i)) ∧
        Pairwise (fun i j => Disjoint (V i) (V j)) ∧
        (∀ i x, x ∈ (A.P α.first).part i → ∀ y, dist y ((C.F α).f t x) < ε → y ∈ V i) ∧
        (∀ i y, y ∈ V i → ∃ x ∈ (A.P α.first).part i, dist y ((C.F α).f t x) < δ) := by
  choose a ha fit using fun h (α : Flag p B h) =>
    HTRange.Geo.margins hr (C.F α) (D.compact α.first) (D.cover α.first) (A.P α.first) δ hd
  obtain ⟨ε,he,hed,small⟩ := common_radius a ha δ hd
  refine ⟨ε,he,hed,?_⟩
  intro h hh α t
  obtain ⟨V,balls,sep,inner,outer⟩ := fit h α t
  exact ⟨V,balls,sep,fun i x hx y hy => inner i x hx y (hy.trans (small h hh α)),outer⟩

/-- All flag families move uniformly little on small parameter simplices. -/
theorem Coherent.motion (C : Coherent D p) (ε : ℝ) (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ h, h ≤ p → ∀ α : Flag p B h,
      ∀ s t : Δ h, dist s t < ρ → ∀ x ∈ D.K α.first,
        dist ((C.F α).f s x) ((C.F α).f t x) < ε := by
  choose a ha close using fun h (α : Flag p B h) =>
    Metric.uniformContinuousOn_iff.mp
      ((isCompact_univ.prod (D.compact α.first)).uniformContinuousOn_of_continuous
        (C.F α).jets.value.continuousOn) ε he
  obtain ⟨ρ,hρ,_,small⟩ := common_radius a ha ε he
  refine ⟨ρ,hρ,?_⟩
  intro h hh α s t hst x hx
  have pair : dist (s,x) (t,x) < a h α := by
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨hst.trans (small h hh α),ha h α⟩
  exact close h α (s,x) ⟨mem_univ _,hx⟩ (t,x) ⟨mem_univ _,hx⟩ pair

end HTRange.Geo
