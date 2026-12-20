import FiniteCritical.GridPartition
import FiniteCritical.CoverMax

/-! # Uniform Whitney data, local finiteness, and the averaging window

The same constants work for every open set in the unit ball. The ball of
radius twice the depth contains an exterior point and every active
smoothing ball. Its volume is at most ten to the dimension times any one
of those ball volumes.
-/

noncomputable section
namespace Critical.GridBuild

open Set Metric MeasureTheory Critical.Overlap

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I : Type*} {O : Set X} {r M : ℕ} {K : ℝ}

/-- Extra geometry of the grid, including both depth bounds and the full-cell
overlap needed for weighted assignment. -/
structure Regular (P : Grid I O r M K) : Prop where
  open_set : IsOpen O
  unit : O ⊆ closedBall 0 1
  lower : ∀ q x, x ∈ P.small q → 3 * P.side q ≤ depth O x
  upper : ∀ q x, x ∈ P.small q → depth O x ≤ 5 * P.side q
  overlap : Critical.Cover.Overlap P.big (M : ℝ)
  geometry : ∃ C : Covering I O, P.small = C.small ∧ P.big = C.big ∧ P.side = C.side

/-- The common averaging ball for a point. -/
def window (O : Set X) (x : X) := ball x (2 * depth O x)

namespace Regular

variable {P : Grid I O r M K} (R : Regular P)

include R

theorem side_le (q : I) (x : X) (h : q ∈ P.active x) : P.side q ≤ depth O x := by
  linarith [R.lower q x ((P.membership x q).mp h), P.positive q]

theorem contains (q : I) (x : X) (h : q ∈ P.active x) :
    closedBall x (P.side q) ⊆ window O x :=
  closedBall_subset_ball (by linarith [R.side_le q x h, P.positive q])

theorem volume [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure] (q : I) (x : X) (h : q ∈ P.active x) :
    ν.real (window O x) ≤ 10 ^ Module.finrank ℝ X * ν.real (ball x (P.side q)) := by
  rw [← Critical.Cover.ball_scale ν x x (by norm_num : (0:ℝ) < 10)]
  exact measureReal_mono (ball_subset_ball
    (by linarith [R.upper q x ((P.membership x q).mp h)])) measure_ball_lt_top.ne

variable [Nontrivial X]

theorem depth_pos (x : X) (hx : x ∈ O) : 0 < depth O x := by
  apply (infDist_pos_iff_notMem_closure (unit_compl_nonempty R.unit)).mp
  rwa [R.open_set.isClosed_compl.closure_eq, notMem_compl_iff]

theorem outside (x : X) (hx : x ∈ O) : ∃ y ∈ window O x, y ∉ O := by
  have hd : infDist x Oᶜ < 2 * depth O x := by
    change depth O x < 2 * depth O x
    linarith [R.depth_pos x hx]
  obtain ⟨y,hy,hdist⟩ := (infDist_lt_iff (unit_compl_nonempty R.unit)).mp hd
  exact ⟨y, mem_ball.mpr ((dist_comm y x).trans_lt hdist), hy⟩

theorem center (x : X) (hx : x ∈ O) : x ∈ window O x :=
  mem_ball_self (mul_pos (by norm_num) (R.depth_pos x hx))

/-- A finite list covers the active indices on an entire neighborhood.
In particular the partition sum on the open set is locally a finite sum. -/
theorem local_finite (x : X) (hx : x ∈ O) :
    ∃ s : Finset I, ∀ y ∈ ball x (depth O x / 2), P.active y ⊆ s := by
  have hd := R.depth_pos x hx
  let hfin := P.largeFinite (depth O x / 10) (by positivity)
  refine ⟨hfin.toFinset, fun y hy i hi => hfin.mem_toFinset.mpr ?_⟩
  change depth O x / 10 ≤ P.side i
  have he := R.upper i y ((P.membership y i).mp hi)
  have hd' : dist y x < depth O x / 2 := mem_ball.mp hy
  linarith [depth_step O x y, dist_comm x y]

end Regular

theorem Profile.grid_regular [Nontrivial X] [ProperSpace X] (B : Profile X r)
    (C : Covering I O) (N : Net X) (hO : IsOpen O) (hunit : O ⊆ closedBall 0 1) :
    Regular (B.grid C N hunit) :=
  ⟨hO, hunit, fun _ _ h => (C.depth_small h).1, fun _ _ h => (C.depth_small h).2,
    C.big_overlap N, ⟨C, rfl, rfl, rfl⟩⟩

/-- For each space and order fix the constants before the open set.
The type of cells may depend on the set. -/
theorem exists_regular_grid (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X] (r : ℕ) :
    ∃ M : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ O : Set X, IsOpen O → O ⊆ closedBall 0 1 →
      ∃ I : Type, ∃ P : Grid I O r M K, Regular P := by
  let _ : ProperSpace X := FiniteDimensional.proper_real X
  obtain ⟨N⟩ := exists_net X
  obtain ⟨B⟩ := exists_profile X r
  refine ⟨N.nodes.card, B.scaleConstant N, (by norm_num : (1:ℝ) ≤ 5).trans (B.five_le N), ?_⟩
  intro O hO hunit
  obtain ⟨I, ⟨C⟩⟩ := exists_covering hO (unit_compl_nonempty hunit)
  exact ⟨I, B.grid C N hunit, B.grid_regular C N hO hunit⟩

end Critical.GridBuild
