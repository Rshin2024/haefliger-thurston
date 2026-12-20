import Range.AContract
import Range.AData
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Compact carriers and separated ball covers of arbitrary sublists of a grid. -/
noncomputable section
namespace HTRange.A
open FiniteTransport Metric Filter
open scoped Topology

variable {p n d B k : ℕ} {g : Grid p n d B} {H : ℝ}

namespace CoverData

variable (L : Layer g H k) (S : Set (Addr p))

/-- Retain a representative precisely when it has an assigned address in the sublist. -/
def keep : Finset (Addr p) := by
  classical
  exact L.reps.filter (fun i => ∃ a ∈ S, L.rep a = i)

lemma mem_keep {i : Addr p} :
    i ∈ keep L S ↔ i ∈ L.reps ∧ ∃ a ∈ S, L.rep a = i := by
  classical
  exact Finset.mem_filter

/-- A head contains just the original slot. A tail can contain a cluster of slots. -/
def coreRad (i : Addr p) := if i.1 ≤ k then L.R i else 2 * L.R i

def outerRad (ε : ℝ) (i : Addr p) :=
  if i.1 ≤ k then L.R i + min (L.R i / 2) (ε / 2) else 3 * L.R i

lemma rpos {i : Addr p} (hi : i ∈ L.reps) : 0 < L.R i :=
  (pow_pos g.pos _).trans_le (L.scale i hi)

lemma radius {i : Addr p} (hi : i ∈ L.reps) {ε : ℝ} (he : 0 < ε) :
    0 < outerRad L ε i ∧ coreRad L i < outerRad L ε i ∧ outerRad L ε i ≤ 4 * L.R i := by
  have hr := rpos L hi
  unfold outerRad coreRad
  split
  · have ht := lt_min (half_pos hr) (half_pos he)
    have hu := min_le_left (L.R i / 2) (ε / 2)
    constructor
    · exact add_pos hr ht
    constructor <;> linarith
  · constructor
    · positivity
    constructor <;> linarith

lemma compactCore :
    IsCompact (⋃ i ∈ keep L S, closedBall (g.center i) (coreRad L i)) :=
  Finset.isCompact_biUnion _ (fun _ _ => isCompact_closedBall _ _)

lemma subset_core (hS : ∀ a ∈ S, Legal B a) :
    g.K S ⊆ ⋃ i ∈ keep L S, closedBall (g.center i) (coreRad L i) := by
  refine closure_minimal ?_ (compactCore L S).isClosed
  intro x hx
  obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp hx
  have hl := hS a ha
  have hi := L.mem a hl
  refine Set.mem_iUnion₂.mpr ⟨L.rep a, (mem_keep L S).mpr ⟨hi, a, ha, rfl⟩, ?_⟩
  have hs : dist x (g.center a) ≤ g.rad a := mem_closedBall.mp hx
  rw [mem_closedBall, coreRad]
  split
  · rename_i h
    obtain ⟨hr, hu⟩ := L.head _ hi h
    rw [hr, ← hu a hl rfl]
    exact hs
  · have hf := L.fit a hl
    linarith only [hs, hf, dist_triangle x (g.center a) (g.center (L.rep a))]

lemma disjoint {ε : ℝ} (he : 0 < ε) {i j : Addr p} (hi : i ∈ L.reps)
    (hj : j ∈ L.reps) (hne : i ≠ j) :
    Disjoint (closedBall (g.center i) (outerRad L ε i))
      (closedBall (g.center j) (outerRad L ε j)) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hx := (mem_closedBall.mp hxi).trans (radius L hi he).2.2
  have hy := (mem_closedBall.mp hxj).trans (radius L hj he).2.2
  exact (L.sep i hi j hj hne).not_ge
    ((dist_triangle_left _ _ _).trans (add_le_add hx hy))

lemma slot_subset {a : Addr p} (ha : a ∈ S) : g.slot a ⊆ g.K S :=
  fun _ hz => subset_closure (Set.mem_iUnion₂.mpr ⟨a, ha, hz⟩)

lemma center_mem {a : Addr p} (ha : a ∈ S) : g.center a ∈ g.K S :=
  slot_subset S ha (mem_closedBall_self (pow_pos g.pos _).le)

/-- In a head, use the convexity of the original closed slot. For the
tail one fixed associated center is already close to every point. -/
lemma visible (hS : ∀ a ∈ S, Legal B a) {ε : ℝ} (he : 0 < ε)
    (hk : 5 * H * g.q^(k+1) < ε) {i : Addr p} (hi : i ∈ keep L S) :
    ∃ a ∈ g.K S, ∀ x ∈ closedBall (g.center i) (outerRad L ε i),
      ∃ b ∈ g.K S, dist x b < ε ∧ segment ℝ a b ⊆ g.K S := by
  obtain ⟨hi, a, ha, hrep⟩ := (mem_keep L S).mp hi
  have hl := hS a ha
  by_cases h : i.1 ≤ k
  · obtain ⟨hr, hu⟩ := L.head i hi h
    have his : i ∈ S := (hu a hl hrep) ▸ ha
    have hn : 0 ≤ g.rad i := (pow_pos g.pos _).le
    refine ⟨g.center i, center_mem S his, ?_⟩
    intro x hx
    have hd := mem_closedBall.mp hx
    rw [outerRad, ite_eq_left h, hr] at hd
    have hlt : dist x (g.center i) < g.rad i + ε :=
      hd.trans_lt (add_lt_add_right ((min_le_right _ _).trans_lt (half_lt_self he)) _)
    obtain ⟨b, hxb, hb⟩ := exists_dist_lt_le he hn hlt
    have hslot : b ∈ g.slot i := mem_closedBall.mpr hb
    exact ⟨b, slot_subset S his hslot, hxb,
      ((convex_closedBall _ _).segment_subset (mem_closedBall_self hn) hslot).trans
        (slot_subset S his)⟩
  · have haK := center_mem (g := g) S ha
    refine ⟨g.center a, haK, ?_⟩
    intro x hx
    refine ⟨g.center a, haK, ?_, ?_⟩
    · have hd := mem_closedBall.mp hx
      rw [outerRad, ite_eq_right h] at hd
      have hf := L.fit a hl
      rw [hrep] at hf
      have hrad : 0 ≤ g.rad a := (pow_pos g.pos _).le
      have ht := L.tail i hi (lt_of_not_ge h)
      linarith only [hd, hf, hrad, ht, hk, dist_triangle_right x (g.center a) (g.center i)]
    · rw [segment_same]
      exact Set.singleton_subset_iff.mpr haK

end CoverData

open CoverData in
theorem compact_of_layer (lay : ∀ k, Nonempty (Layer g H k)) (S : Set (Addr p))
    (hS : ∀ a ∈ S, Legal B a) : IsCompact (g.K S) := by
  obtain ⟨L⟩ := lay 0
  exact (compactCore L S).of_isClosed_subset isClosed_closure (subset_core L S hS)

open CoverData in
theorem cover_of_layer (lay : ∀ k, Nonempty (Layer g H k)) (S : Set (Addr p))
    (hS : ∀ a ∈ S, Legal B a) : Cover (g.K S) := by
  classical
  intro ε he
  have hlim : Tendsto (fun k : ℕ => 5 * H * g.q^(k+1)) atTop (𝓝 0) := by
    have hq := tendsto_pow_atTop_nhds_zero_of_lt_one g.pos.le g.small
    simpa only [pow_succ, zero_mul, mul_zero] using (hq.mul_const g.q).const_mul (5 * H)
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds he)).exists
  obtain ⟨L⟩ := lay k
  let f := (Fintype.equivFin ↥(keep L S)).symm
  have hi (i) := ((mem_keep L S).mp (f i).property).1
  refine ⟨Fintype.card ↥(keep L S), fun i => g.center (f i).val,
    fun i => outerRad L ε (f i).val, fun i => (radius L (hi i) he).1, ?_, ?_, ?_⟩
  · intro i j hij
    exact CoverData.disjoint L he (hi i) (hi j)
      (fun h => hij (f.injective (Subtype.ext h)))
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (subset_core L S hS hx)
    obtain ⟨i, hia⟩ := f.surjective ⟨a,ha⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change x ∈ ball (g.center (f i).val) (outerRad L ε (f i).val)
    rw [hia]
    exact closedBall_subset_ball (radius L ((mem_keep L S).mp ha).1 he).2.1 hxa
  · intro i
    exact visible L S hS he hk (f i).property

end HTRange.A
