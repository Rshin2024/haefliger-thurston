import FiniteDirect.Recovery
import FiniteDirect.BoxRestrict
import FiniteDirect.BoxBrick
import FiniteDirect.PlaqueChartsRecenter

/-!
# Reading finitely many center germs on one small copy of the cube

All choices of representatives agree eventually for positive scales tending
to zero. The neighborhood depends on the finite family of labels, including
the face equalities used by a given chain, and need not work on every label.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery.Scale

open FiniteTransport FiniteTransport.Box FiniteTransport.Plaque Filter
open FiniteOrderTools Strip
open scoped Topology ContDiff

variable {n k m : ℕ} {c : ℝ} {T U : Data n k} {a : Δ k} {x : E n}

/-- Pull a two-endpoint transport back by the constant spatial homothety. -/
def rescale (c : ℝ) (T : Data n k) : Data n k :=
  fun s t y => c⁻¹ • T s t (c • y)

def coord (c : ℝ) (φ : ChartMap n k) : ChartMap n k :=
  fun p => c⁻¹ • φ (p.1,c • p.2)

omit [FiniteDirect.Regularity] in
theorem rescale_here (h : Here T U a (c • x)) :
    Here (rescale c T) (rescale c U) a x := by
  have ht : Continuous (fun p : Δ k × Δ k × E n => (p.1,p.2.1,c • p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk ((continuous_const (y:=c)).smul continuous_snd.snd))
  filter_upwards [(ht.tendsto (a,a,x)).eventually h] with p he
  exact congrArg (fun y : E n => c⁻¹ • y) he

theorem rescale_chart (hc : 0 < c) (h : ChartAt T a (c • x)) :
    ChartAt (rescale c T) a x := by
  obtain ⟨φ,ψ,hφ⟩ := h
  have ht : ContDiff ℝ FiniteDirect.order
      (fun p : Parameters k × E n => (p.1,c • p.2)) :=
    contDiff_fst.prodMk ((contDiff_const (c:=c)).smul contDiff_snd)
  have hu : Continuous (fun p : Δ k × E n => (p.1,c • p.2)) :=
    continuous_fst.prodMk ((continuous_const (y:=c)).smul continuous_snd)
  have hv : Continuous (fun p : Δ k × Δ k × E n => (p.1,p.2.1,c • p.2.2)) :=
    continuous_fst.prodMk (hu.comp continuous_snd)
  refine ⟨coord c φ,coord c ψ,?_,?_,?_,?_⟩
  · obtain ⟨W,ho,hw,hf,hg⟩ := hφ.smooth
    exact ⟨(fun p => (p.1,c • p.2)) ⁻¹' W, ho.preimage ht.continuous, hw,
      (contDiffOn_const (c:=c⁻¹)).smul (hf.comp ht.contDiffOn (Set.mapsTo_preimage _ _)),
      (contDiffOn_const (c:=c⁻¹)).smul (hg.comp ht.contDiffOn (Set.mapsTo_preimage _ _))⟩
  · simp only [coord,hφ.center.1,hφ.center.2,inv_smul_smul₀ hc.ne',and_self]
  · filter_upwards [(hu.tendsto (a,x)).eventually hφ.inverse] with p hp
    simp only [coord,smul_inv_smul₀ hc.ne',hp.1,hp.2,inv_smul_smul₀ hc.ne',and_self]
  · filter_upwards [(hv.tendsto (a,a,x)).eventually hφ.transport] with p hp
    simp only [rescale,coord,smul_inv_smul₀ hc.ne',hp]

omit [FiniteDirect.Regularity] in
theorem cube_maps (hc : 0 < c) (h1 : c ≤ 1) (hx : x ∈ (unitRegion n).K) :
    c • x ∈ (unitRegion n).K := by
  intro i
  change -1 ≤ c * x i ∧ c * x i ≤ 1
  obtain ⟨hlo,hhi⟩ := hx i
  exact ⟨(show -1 ≤ c * -1 by linarith).trans (mul_le_mul_of_nonneg_left hlo hc.le),
    (mul_le_mul_of_nonneg_left hhi hc.le).trans (by simpa)⟩

theorem valid_on_cube (hc : 0 < c) (h : ∀ a x, x ∈ (unitRegion n).K →
    ChartAt T a (c • x)) : Valid (unitRegion n) (rescale c T) :=
  ⟨fun a x hx => rescale_chart hc (h a x hx), fun _ _ hx => False.elim hx⟩

omit [FiniteDirect.Regularity] in
/-- A single scalar neighborhood works at every parameter and spatial point. -/
theorem eventually_on_cube {P : Δ k → E n → Prop}
    (ho : IsOpen {p : Δ k × E n | P p.1 p.2}) (hz : ∀ a, P a 0) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ a x, x ∈ (unitRegion n).K → P a (c • x) := by
  have hk : IsCompact ((Set.univ : Set (Δ k)) ×ˢ (unitRegion n).K) :=
    isCompact_univ.prod (unit_compact n)
  have he : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ z ∈ (Set.univ : Set (Δ k)) ×ˢ (unitRegion n).K,
      P z.1 (c • z.2) := by
    apply hk.eventually_forall_of_forall_eventually
    intro z _
    have hm : Continuous (fun y : ℝ × Δ k × E n => (y.2.1,y.1 • y.2.2)) :=
      continuous_snd.fst.prodMk (continuous_fst.smul continuous_snd.snd)
    exact (hm.tendsto (0,z)).eventually (ho.eventually_mem
      (show (z.1,(0:ℝ) • z.2) ∈ {p : Δ k × E n | P p.1 p.2} by
        rw [zero_smul]; exact hz _))
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ h a x hx =>
    h (a,x) ⟨Set.mem_univ _,hx⟩


theorem eventually_valid (h : Valid (center n) T) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), Valid (unitRegion n) (rescale c T) := by
  have hall := eventually_on_cube (P := ChartAt T) (isOpen_chartAt T)
    (fun a => h.chart a 0 (Set.mem_singleton _))
  filter_upwards [hall,self_mem_nhdsWithin] with c h hc
  exact valid_on_cube hc h

omit [FiniteDirect.Regularity] in
theorem eventually_equal (h : Box.EqOn (center n) T U) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), Box.EqOn (unitRegion n) (rescale c T) (rescale c U) := by
  have ho : IsOpen {p : Δ k × E n | Here T U p.1 p.2} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have he : Continuous (fun p : Δ k × E n => (p.1,p.1,p.2)) :=
      continuous_fst.prodMk (continuous_fst.prodMk continuous_snd)
    exact (he.tendsto z).eventually (eventually_eventually_nhds.mpr hz)
  have hall := eventually_on_cube (P := Here T U) ho
    (fun a => h a 0 (Set.mem_singleton _))
  exact hall.mono fun _ hw a x hx => rescale_here (hw a x hx)

abbrev Cube (n k : ℕ) := Box.Germ (unitRegion n) k

open scoped Classical in
/-- A total assignment is convenient for additive extension. Only the valid
branch will be used on the finitely many simplices in each calculation. -/
def enlarge (c : ℝ) (u : Cell n k) : Cube n k :=
  if h : Valid (unitRegion n) (rescale c (rep u)) then
    ofData _ _ h
  else Box.zero _ _

theorem eventually_rep (u : Cell n k) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), Box.EqOn (unitRegion n) (rep (enlarge c u)) (rescale c (rep u)) := by
  filter_upwards [eventually_valid (valid u)] with c hc
  rw [enlarge, dite_eq_left hc]
  exact rep_ofData _ _ _

theorem eventually_pull (v : V m → V k) (u : Cell n k) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), pull v (enlarge c u) = enlarge c (pull v u) := by
  filter_upwards [eventually_rep u, eventually_rep (pull v u),
    eventually_equal (rep_pull v u)] with c hu hv he
  apply (Box.eq_iff _ _).mpr
  exact ((rep_pull v _).trans (hu.pull v)).trans (he.symm.trans hv.symm)

omit [FiniteDirect.Regularity] in
/-- Restriction uses the ambient spatial germs, with no change of parameters. -/
theorem atCenter (n : ℕ) : Box.Sub (center n) (unitRegion n) where
  domain := Set.singleton_subset_iff.mpr (unit_origin n)
  fixed := Set.empty_subset _

theorem valid_scale (hc : 0 < c) (h1 : c ≤ 1) (u : Cube n k) :
    Valid (unitRegion n) (rescale c (rep u)) :=
  valid_on_cube hc fun a _ hx => (valid u).chart a _ (cube_maps hc h1 hx)

def shrink (hc : 0 < c) (h1 : c ≤ 1) (u : Cube n k) : Cube n k :=
  ofData _ _ (valid_scale hc h1 u)

theorem shrink_rep (hc : 0 < c) (h1 : c ≤ 1) (u : Cube n k) :
    Box.EqOn (unitRegion n) (rep (shrink hc h1 u)) (rescale c (rep u)) :=
  rep_ofData _ _ _

theorem shrink_pull (hc : 0 < c) (h1 : c ≤ 1) (v : V m → V k) (u : Cube n k) :
    shrink hc h1 (pull v u) = pull v (shrink hc h1 u) := by
  apply (Box.eq_iff _ _).mpr
  apply (shrink_rep hc h1 (pull v u)).trans
  apply Box.EqOn.trans _ (((rep_pull v _).trans ((shrink_rep hc h1 u).pull v)).symm)
  exact fun a x hx => rescale_here (rep_pull v u a _ (cube_maps hc h1 hx))

def shrinkMap (n : ℕ) (hc : 0 < c) (h1 : c ≤ 1) :
    Strip.Map (obj (unitRegion n)) (obj (unitRegion n)) where
  app u := shrink hc h1 u
  natural v u := shrink_pull hc h1 v u

theorem eventually_shrink (u : Cube n k) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (hc : 0 < c) (h1 : c ≤ 1),
      enlarge c ((atCenter n).proj u) = shrink hc h1 u := by
  filter_upwards [eventually_rep ((atCenter n).proj u), eventually_equal ((atCenter n).rep_eq u)]
    with c hv he
  intro hc h1
  exact (Box.eq_iff _ _).mpr ((hv.trans he).trans (shrink_rep hc h1 u).symm)

end FiniteDirect.Recovery.Scale

