import Range.CJets
import Range.CSize
import Range.CMovieY

/-! # The straightened labels have a common jet bound after normalization -/

namespace HTRange.C
open FiniteTransport Critical.Component Filter Equiv

variable {n r m k : ℕ} {M : Marks}

def StraightX (x : XObj n r Set.univ k) : Prop :=
  UnitX x ∧ AffinePlot x

def StraightY (x : YObj n r M Set.univ k) : Prop :=
  StraightX x.base ∧ ∀ i l, StraightX (x.entry i l)

theorem AffinePlot.pull {x : XObj n r Set.univ k} (h : AffinePlot x)
    (u : Fin (m+1) → Fin (k+1)) : AffinePlot (x.pull u) := by
  intro s y
  let w := (x.val.val (stdSimplex.map u (origin m)))⁻¹ y
  change x.val.val (stdSimplex.map u s) w =
    ∑ i, s.val i • x.val.val (stdSimplex.map u (stdSimplex.vertex i)) w
  rw [h, movie_sum_map u s (fun j => x.val.val (stdSimplex.vertex j) w)]
  simp only [stdSimplex.map_vertex]

theorem StraightX.pull {x : XObj n r Set.univ k} (h : StraightX x)
    (u : Fin (m+1) → Fin (k+1)) : StraightX (x.pull u) :=
  ⟨h.1.reparam (stdSimplex.map u) (stdSimplex.continuous_map u), h.2.pull u⟩

theorem StraightY.pull {x : YObj n r M Set.univ k} (h : StraightY x)
    (u : Fin (m+1) → Fin (k+1)) : StraightY (x.pull u) :=
  ⟨h.1.pull u, fun i l => (h.2 i l).pull u⟩

theorem straightX_end (hr : 2 ≤ r) {x : XObj n r Set.univ k} (hx : Tiny x)
    (hu : UnitX x) : StraightX ((movieX n r hr).endpoint true x) :=
  ⟨movieX_support hr hx hu, movieX_affine hr hx⟩

theorem straightY_end (hr : 2 ≤ r) {x : YObj n r M Set.univ k} (hx : AllTiny x)
    (hu : UnitY x) : StraightY ((movieY n r M hr).endpoint true x) := by
  constructor
  · rw [movieY_true_base hr hx]
    exact straightX_end hr hx.1 hu.1
  · intro i l
    rw [movieY_true_entry hr hx i l]
    exact straightX_end hr (hx.2 i l) (hu.2 i l)

theorem StraightX.good {x : XObj n r Set.univ k} (h : StraightX x) :
    ∀ᶠ c in atTop, GoodX c x := by
  obtain ⟨c, _, hc⟩ := affine_jet x h.2
  exact (eventually_ge_atTop c).mono fun _ he =>
    (show GoodX c x from ⟨h.1, hc⟩).mono he

theorem StraightY.good {x : YObj n r M Set.univ k} (h : StraightY x) :
    ∀ᶠ c in atTop, Good c x := by
  have he : ∀ᶠ c in atTop, ∀ i l, GoodX c (x.entry i l) :=
    eventually_all.mpr fun i => eventually_all.mpr fun l => (h.2 i l).good
  exact (h.1.good.and he).mono fun _ hc => ⟨hc.1,hc.2⟩

theorem common_bound (z : (Y n r M Set.univ).C k) (h : ∀ x ∈ z.support, StraightY x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ z.support, Good c x := by
  have he : ∀ᶠ c in atTop, ∀ x ∈ z.support, Good c x :=
    (eventually_all_finset z.support).mpr fun x hx => (h x hx).good
  exact ((eventually_gt_atTop 0).and he).exists

end HTRange.C
