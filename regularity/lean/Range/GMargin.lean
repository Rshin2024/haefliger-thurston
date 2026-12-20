import Range.GBalls
import Range.GBase
import Range.BSplit
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform margins for compact chart families

Separate the images of the clopen pieces at one parameter by disjoint
closed thickenings. A choice of coordinate-ball regions at that parameter
persists on a parameter neighborhood. Compactness makes the inner radius
uniform, without requiring a metric on the parameter space.
-/
noncomputable section
namespace HTRange.Geo
open FiniteTransport Filter Metric Set
open scoped Topology

variable {n r : ℕ} {K : Set (E n)} {T ι : Type} [TopologicalSpace T]

private lemma positive_radius {p : ℝ → Prop} (h : ∀ᶠ ε in 𝓝 (0 : ℝ), p ε) :
    ∃ ε : ℝ, 0 < ε ∧ p ε := by
  have h' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ε := h.filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,he,hpos⟩ := (h'.and self_mem_nhdsWithin).exists
  exact ⟨ε,hpos,he⟩

private lemma compact_piece (hK : IsCompact K) (P : Partition K ι) (i : ι) :
    IsCompact (P.part i) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h := (P.split i).clopen.isClosed.isCompact.image continuous_subtype_val
  have e : Subtype.val '' (Subtype.val ⁻¹' P.part i : Set K) = P.part i := by
    ext x
    exact ⟨fun ⟨y,hy,e⟩ => e ▸ hy, fun hx => ⟨⟨x,(P.split i).sub hx⟩,hx,rfl⟩⟩
  rwa [e] at h

private lemma union_open {V : Set (E n)} (h : BallUnion r V) : IsOpen V := by
  obtain ⟨_,_,_,hB,_,rfl⟩ := h
  exact isOpen_iUnion fun i => (hB i).1

private lemma separate_images (F : ChartOn r T K) (P : Partition K ι) (t : T) :
    Pairwise (fun i j => Disjoint (F.f t '' P.part i) (F.f t '' P.part j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
  have he := F.inj t ((P.split j).sub hy) ((P.split i).sub hx) hxy
  exact Set.disjoint_left.mp (P.pair hij) hx (he ▸ hy)

private lemma small_disjoint [Finite ι] (L : ι → Set (E n)) (hc : ∀ i, IsCompact (L i))
    (hd : Pairwise (fun i j => Disjoint (L i) (L j))) :
    ∀ᶠ ρ in 𝓝 (0 : ℝ), Pairwise (fun i j =>
      Disjoint (cthickening ρ (L i)) (cthickening ρ (L j))) := by
  unfold Pairwise
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : i = j
  · exact Eventually.of_forall fun _ hij => (hij h).elim
  obtain ⟨η,hη,sep⟩ := (hd h).exists_cthickenings (hc i) (hc j).isClosed
  filter_upwards [eventually_lt_nhds hη] with ρ hρ _
  exact sep.mono (cthickening_mono hρ.le _) (cthickening_mono hρ.le _)

private lemma uniform_motion (F : ChartOn r T K) (hK : IsCompact K) (t : T)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ u in 𝓝 t, ∀ x ∈ K, dist (F.f u x) (F.f t x) < a := by
  apply hK.eventually_forall_of_forall_eventually
  intro x _
  have hc : Continuous (fun z : T × E n => dist (F.f z.1 z.2) (F.f t z.2)) :=
    F.jets.value.dist ((F.jets.regular t).continuous.comp continuous_snd)
  exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using ha))

private def Fits (F : ChartOn r T K) (P : Partition K ι) (δ ε : ℝ) (t : T) : Prop :=
  ∃ V : ι → Set (E n),
    (∀ i, BallUnion r (V i)) ∧
    Pairwise (fun i j => Disjoint (closure (V i)) (closure (V j))) ∧
    (∀ i x, x ∈ P.part i → ∀ y, dist y (F.f t x) < ε → y ∈ V i) ∧
    (∀ i y, y ∈ closure (V i) → ∃ x ∈ P.part i, dist y (F.f t x) < δ)

private lemma near_one [Finite ι] (F : ChartOn r T K) (hK : IsCompact K)
    (P : Partition K ι) (δ : ℝ) (hd : 0 < δ) (t : T)
    (hb : ∀ (i : ι) (U : Set (E n)), IsOpen U → MapsTo (F.f t) (P.part i) U →
      ∃ V, BallUnion r V ∧ MapsTo (F.f t) (P.part i) V ∧ V ⊆ U) :
    ∀ᶠ z : ℝ × T in 𝓝 ((0 : ℝ), t), Fits F P δ z.1 z.2 := by
  let L := fun i => F.f t '' P.part i
  have hc (i : ι) : IsCompact (L i) := (compact_piece hK P i).image (F.jets.regular t).continuous
  obtain ⟨a,ha,sep,haδ⟩ := positive_radius
    ((small_disjoint L hc (separate_images F P t)).and (eventually_lt_nhds (half_pos hd)))
  choose V ball hV sub using fun i =>
    hb i (thickening a (L i)) isOpen_thickening
      (fun x hx => self_subset_thickening ha (L i) ⟨x,hx,rfl⟩)
  have clo (i : ι) : closure (V i) ⊆ cthickening a (L i) :=
    (closure_mono (sub i)).trans (closure_thickening_subset_cthickening a _)
  have inner : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ i, thickening b (L i) ⊆ V i := by
    apply eventually_all.mpr
    intro i
    obtain ⟨c,hc',inc⟩ := (hc i).exists_thickening_subset_open (union_open (ball i))
      (Set.mapsTo_iff_image_subset.mp (hV i))
    filter_upwards [eventually_lt_nhds hc'] with b hb'
    exact (thickening_mono hb'.le _).trans inc
  obtain ⟨b,hb',incl,hbδ⟩ := positive_radius (inner.and (eventually_lt_nhds hd))
  have hε : ∀ᶠ z : ℝ × T in 𝓝 ((0 : ℝ), t), z.1 < b / 2 :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds (half_pos hb'))
  filter_upwards [hε, continuous_snd.continuousAt.eventually
    (uniform_motion F hK t (half_pos hb'))] with z hz move
  refine ⟨V,ball,fun i j hij => (sep hij).mono (clo i) (clo j),?_,?_⟩
  · intro i x hx y hy
    apply incl i
    refine mem_thickening_iff.mpr ⟨_,⟨x,hx,rfl⟩,?_⟩
    exact (dist_triangle y (F.f z.2 x) (F.f t x)).trans_lt
      ((add_lt_add (hy.trans hz) (move x ((P.split i).sub hx))).trans_eq (add_halves b))
  · intro i y hy
    have hy' := cthickening_subset_thickening' (half_pos hd) haδ (L i) (clo i hy)
    obtain ⟨_,⟨x,hx,rfl⟩,hyx⟩ := mem_thickening_iff.mp hy'
    refine ⟨x,hx,(dist_triangle y (F.f t x) (F.f z.2 x)).trans_lt ?_⟩
    rw [dist_comm (F.f t x)]
    have hm := (move x ((P.split i).sub hx)).trans (div_lt_div_of_pos_right hbδ (by norm_num : (0 : ℝ) < 2))
    exact (add_lt_add hyx hm).trans_eq (add_halves δ)

private lemma simultaneous [CompactSpace T] [Finite ι] (F : ChartOn r T K) (hK : IsCompact K)
    (P : Partition K ι) (δ : ℝ) (hd : 0 < δ)
    (hb : ∀ (t : T) (i : ι) (U : Set (E n)), IsOpen U → MapsTo (F.f t) (P.part i) U →
      ∃ V, BallUnion r V ∧ MapsTo (F.f t) (P.part i) V ∧ V ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∀ t, Fits F P δ ε t := by
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ (univ : Set T), Fits F P δ ε t := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    exact near_one F hK P δ hd t (hb t)
  obtain ⟨ε,he,hε,g⟩ := positive_radius ((eventually_lt_nhds hd).and h)
  exact ⟨ε,he,hε,fun t => g t (mem_univ _)⟩


/-- Uniform inner radii and disjoint closures, with the outer estimate also
valid on the closures. Neither the parameter nor the index type needs to
be nonempty. -/
theorem margins_closure [CompactSpace T] [Finite ι] (hr : 1 ≤ r)
    (F : ChartOn r T K) (hK : IsCompact K) (cov : Cover K) (P : Partition K ι)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∀ t, ∃ V : ι → Set (E n),
      (∀ i, BallUnion r (V i)) ∧
      Pairwise (fun i j => Disjoint (closure (V i)) (closure (V j))) ∧
      (∀ i x, x ∈ P.part i → ∀ y, dist y (F.f t x) < ε → y ∈ V i) ∧
      (∀ i y, y ∈ closure (V i) → ∃ x ∈ P.part i, dist y (F.f t x) < δ) := by
  apply simultaneous F hK P δ hd
  intro t i U ho hs
  exact ball_region (compact_piece hK P i) (cov.restrict hK (P.split i))
    (F.f t) (F.jets.regular t) hr ho hs ((F.inj t).mono (P.split i).sub)
    (fun x hx => F.reg t x ((P.split i).sub hx))

/-- Carrier neighborhoods with a common positive inner margin over all parameters. -/
theorem margins [CompactSpace T] [Finite ι] (hr : 1 ≤ r)
    (F : ChartOn r T K) (hK : IsCompact K) (cov : Cover K) (P : Partition K ι)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, ∃ V : ι → Set (E n),
      (∀ i, BallUnion r (V i)) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ i x, x ∈ P.part i → ∀ y, dist y (F.f t x) < ε → y ∈ V i) ∧
      (∀ i y, y ∈ V i → ∃ x ∈ P.part i, dist y (F.f t x) < δ) := by
  obtain ⟨ε,he,_,h⟩ := margins_closure hr F hK cov P δ hd
  refine ⟨ε,he,fun t => ?_⟩
  obtain ⟨V,hV,sep,inner,outer⟩ := h t
  exact ⟨V,hV,fun _ _ hij => (sep hij).mono subset_closure subset_closure,
    inner,fun i y hy => outer i y (subset_closure hy)⟩

end HTRange.Geo

