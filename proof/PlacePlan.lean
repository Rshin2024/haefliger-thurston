import PlaceSlot
import RapidAssemble

/-!
# Placing a uniformly controlled row of slots

A plan gives the row, two scaling exponents and the separated first-axis
regions. The geometric and analytic hypotheses are satisfied below for
the three address sweeps constructed in the assembly algebra.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Set Metric Real Assembly

structure Plan (I S : Type) where
  owner : I → S
  A : I → ℝ
  L : S → ℝ
  D : S → ℝ
  q : I → ℝ
  radius : I → ℝ
  area : I → Set ℝ
  nonneg : ∀ i, 0 ≤ A i
  lower : ∀ s, 0 ≤ L s
  middle : ∀ s, 0 ≤ D s
  floor : ∀ i, L (owner i) ≤ A i
  cap : ∀ i, D (owner i) ≤ A i
  growth : Rates.Growth owner A
  positions : Moderate A q
  small : ∀ i, radius i ≤ 1/2
  fit : ∀ i x, |x| ≤ radius i → shift (L (owner i)) (D (owner i)) (q i) x ∈ area i
  apart : ∀ i j, owner i = owner j → i ≠ j → Disjoint (area i) (area j)

namespace Plan

variable {I S D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] (B : Plan I S)
  {K : ℝ} {x : I → Diff (Space D P)}

def tile (B : Plan I S) (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (K : ℝ) (i : I) : Set (Space D P) :=
  Prod.fst ⁻¹' B.area i ∩ room D P K (B.L (B.owner i))

lemma separate (K : ℝ) : Smooth.separate B.owner (B.tile D P K) := by
  intro i j he hn
  exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (B.apart i j he hn) hi.1 hj.1

lemma tile_bounded (hK : 0 ≤ K) (i : I) : B.tile D P K i ⊆ closedBall 0 K :=
  fun _ h => room_bounded (B.lower _) hK h.2

def delta (i : I) := exp (-B.D (B.owner i)) * B.q i

lemma delta_moderate : Moderate B.A B.delta := by
  have hb : Rates.Cost B.A B.q := B.positions.2
  have h₀ (i) := B.positions.1 i
  refine ⟨fun i => mul_nonneg (exp_pos _).le (h₀ i),hb.smaller ?_⟩
  intro i
  exact mul_le_of_le_one_left (h₀ i)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (B.middle _)))

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

def image (K : ℝ) (x : I → Diff (Space D P)) (i : I) :=
  transform K (B.L (B.owner i)) (B.D (B.owner i)) (B.q i) (x i)

lemma chart_tile (hK : 1 ≤ K) (i : I) :
    MapsTo (chart D P K (B.L (B.owner i)) (B.D (B.owner i)) (B.q i))
      (window D P K (B.radius i)) (B.tile D P K i) := by
  intro z hz
  refine ⟨?_,chart_room _ (B.middle _) (B.positions.1 i) (B.small _) hK hz⟩
  rw [mem_preimage,chart_formula _ (B.middle _) (B.positions.1 i) (B.small _) hz]
  exact B.fit _ _ (in_window hz).1

lemma image_fixes (hK : 1 ≤ K) (hx : ∀ i, Fixes (window D P K (B.radius i)) (x i)) :
    ∀ i, Fixes (B.tile D P K i) (B.image K x i) :=
  fun i => transformed_support _ _ _ _ (hx i) (B.chart_tile hK i)

theorem image_decay (hx : ∀ i, Fixes (window D P K (B.radius i)) (x i)) (h : Both B.A x) :
    Both B.A (B.image K x) := by
  let y := fun i => linearChange (scaling D P (-B.D (B.owner i))) (x i)
  let g := fun i => mover (D × P) K (B.delta i)
  have hy : Both B.A y := scaling_both (s:=fun i => -B.D (B.owner i))
    (fun i => by rw [abs_neg,abs_of_nonneg (B.middle _)]; exact B.cap i) h
  have hs (i) : Fixes (work _ K) (y i) :=
    ThinArray.fixes_linear _ (hx i) (scale_in_work (B.middle _) (B.small _))
  have hg : Controlled B.A (work _ K) g := mover_controlled B.nonneg B.delta_moderate K
  have h' := hy.conjugate B.nonneg (in_work K).1 (in_work K).2 hs hg
  exact scaling_both (s:=fun i => -B.L (B.owner i))
    (fun i => by rw [abs_neg,abs_of_nonneg (B.lower _)]; exact B.floor i) h'

theorem assemble (hK : 1 ≤ K) (hx : ∀ i, Fixes (window D P K (B.radius i)) (x i))
    (h : Both B.A x) :
    ∃ y : S → Diff (Space D P), Both B.L y ∧ Pack B.owner (B.tile D P K) (B.image K x) y :=
  Rapid.assemble B.growth B.nonneg B.floor (B.image_decay hx h) (B.separate K)
    (B.image_fixes hK hx) (B.tile_bounded (zero_le_one.trans hK))

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma output_room {x : I → Diff (Space D P)} {y : S → Diff (Space D P)}
    (h : Pack B.owner (B.tile D P K) x y) (o : S) : Fixes (room D P K (B.L o)) (y o) :=
  fun p hp => h.outside o p (fun _ hi hu => hp (hi ▸ hu.2))

end Plan
end HaefligerThurston.Placement
