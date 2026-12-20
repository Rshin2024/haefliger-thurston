import FiniteCritical.AllocationDefs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Finite ball extraction and two elementary packing inequalities.

The mass of a set on the source counts only those rows whose entire
cell is contained in that set. This does not require a measure on the
space of rows. On the target we use a finitely supported probability,
as in `Critical.Allocation.DualBound`.
-/

namespace Critical.Cover
open Set Metric
open scoped Classical

variable {E Q G I : Type*}

section Extraction
variable [PseudoMetricSpace E]

/-- Greedy disjoint extraction, including containment of the whole rejected ball. -/
theorem extract (s : Finset I) (c : I → E) (r : I → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) :
    ∃ d : Finset I, d ⊆ s ∧
      (d : Set I).PairwiseDisjoint (fun i => ball (c i) (r i)) ∧
      ∀ i ∈ s, ∃ j ∈ d, ball (c i) (r i) ⊆ ball (c j) (3 * r j) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s r hs
      let b := fun i => ball (c i) (r i)
      let rest := s.filter fun i => Disjoint (b m) (b i)
      have hsub : rest ⊆ s := Finset.filter_subset _ _
      have hlt : rest ⊂ s := by
        refine (Finset.ssubset_iff_of_subset hsub).2 ⟨m, hm, ?_⟩
        intro h
        have e := (Finset.mem_filter.mp h).2
        have w : c m ∈ b m := mem_ball_self (hr m hm)
        exact Set.disjoint_left.mp e w w
      obtain ⟨d, hd, hdis, hcover⟩ := ih rest hlt (fun i hi => hr i (hsub hi))
      refine ⟨insert m d, Finset.insert_subset hm (hd.trans hsub), ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact hdis.insert (fun i hi _ => (Finset.mem_filter.mp (hd hi)).2)
      · intro i hi
        by_cases e : Disjoint (b m) (b i)
        · obtain ⟨j, hj, hji⟩ := hcover i (Finset.mem_filter.mpr ⟨hi,e⟩)
          exact ⟨j, Finset.mem_insert_of_mem hj, hji⟩
        · obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.mp e
          refine ⟨m, Finset.mem_insert_self _ _, ball_subset_ball' ?_⟩
          have hx' : dist x (c m) < r m := mem_ball.mp hx
          have hy' : dist (c i) x < r i := by
            rw [dist_comm]
            exact mem_ball.mp hy
          linarith [dist_triangle (c i) x (c m), hmax i hi]
    · exact ⟨∅, Finset.empty_subset _, by simp, fun i hi => (hs ⟨i,hi⟩).elim⟩

end Extraction

/-- Atomic mass, directly in the finite-sum convention of the minimax theorem. -/
noncomputable def mass (t : Finset E) (w : E → ℝ) (B : Set E) : ℝ :=
  ∑ x ∈ t, B.indicator w x

/-- Source charge carried by the cells entirely in `B`. -/
noncomputable def charge (s : Finset Q) (cell : Q → Set E) (u : Q → ℝ)
    (B : Set E) : ℝ :=
  ∑ q ∈ s, if cell q ⊆ B then u q else 0

/-- Pointwise overlap on the full cells, including boundary points. -/
def Overlap (cell : Q → Set E) (D : ℝ) : Prop :=
  ∀ (s : Finset Q) (x : E), (∑ q ∈ s, (cell q).indicator (fun _ => (1 : ℝ)) x) ≤ D

section Mass

variable {t : Finset E} {w : E → ℝ} {s : Finset Q} {cell : Q → Set E}
    {u : Q → ℝ} {D : ℝ}

theorem mass_univ (hn : (∑ x ∈ t, w x) = 1) : mass t w univ = 1 := by
  simpa [mass] using hn

theorem mass_packing (hw : ∀ x ∈ t, 0 ≤ w x) (hn : (∑ x ∈ t, w x) = 1)
    (d : Finset I) (B : I → Set E)
    (hdis : (d : Set I).PairwiseDisjoint B) :
    ∑ i ∈ d, mass t w (B i) ≤ 1 := by
  unfold mass
  rw [Finset.sum_comm, ← hn]
  refine Finset.sum_le_sum fun x hx => ?_
  by_cases h : ∃ i ∈ d, x ∈ B i
  · obtain ⟨i, hi, hxi⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi, Set.indicator_of_mem hxi]
    intro j hj hji
    exact Set.indicator_of_notMem
      (fun hxj => hji (Set.pairwiseDisjoint_iff.mp hdis hj hi ⟨x,hxj,hxi⟩)) _
  · rw [Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem
        (fun hxi => h ⟨i,hi,hxi⟩) w)]
    exact hw x hx

theorem charge_single (hu : ∀ q ∈ s, 0 ≤ u q) {q : Q} (hq : q ∈ s)
    {B : Set E} (hb : cell q ⊆ B) : u q ≤ charge s cell u B := by
  unfold charge
  have h : ∀ i ∈ s, 0 ≤ if cell i ⊆ B then u i else 0 := by
    intro i hi
    split
    · exact hu i hi
    · exact le_rfl
  simpa [hb] using Finset.single_le_sum h hq

theorem charge_le_sum (hu : ∀ q ∈ s, 0 ≤ u q) (B : Set E) :
    charge s cell u B ≤ ∑ q ∈ s, u q := by
  unfold charge
  refine Finset.sum_le_sum fun q hq => ?_
  split
  · exact le_rfl
  · exact hu q hq

theorem charge_packing (hu : ∀ q ∈ s, 0 ≤ u q)
    (hc : ∀ q ∈ s, (cell q).Nonempty) (d : Finset I) (B : I → Set E)
    (hdis : (d : Set I).PairwiseDisjoint B) :
    ∑ i ∈ d, charge s cell u (B i) ≤ ∑ q ∈ s, u q := by
  unfold charge
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q hq => ?_
  by_cases h : ∃ i ∈ d, cell q ⊆ B i
  · obtain ⟨i, hi, hqi⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left hqi]
    intro j hj hji
    refine ite_eq_right (fun hqj => hji ?_)
    obtain ⟨x,hx⟩ := hc q hq
    exact Set.pairwiseDisjoint_iff.mp hdis hj hi ⟨x,hqj hx,hqi hx⟩
  · rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (fun hqi => h ⟨i,hi,hqi⟩))]
    exact hu q hq

/-- Charging several rows against one selected larger ball costs no extra
factor in the number of smaller rows. -/
theorem charge_cover (hu : ∀ q ∈ s, 0 ≤ u q)
    {a : Finset Q} (ha : a ⊆ s) (d : Finset I) (B : I → Set E)
    (hcov : ∀ q ∈ a, ∃ i ∈ d, cell q ⊆ B i) :
    ∑ q ∈ a, u q ≤ ∑ i ∈ d, charge s cell u (B i) := by
  unfold charge
  rw [Finset.sum_comm]
  have nn (q : Q) (hq : q ∈ s) (i : I) (_ : i ∈ d) :
      0 ≤ if cell q ⊆ B i then u q else 0 := by
    split
    · exact hu q hq
    · exact le_rfl
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg ha
    (fun q hq _ => Finset.sum_nonneg (nn q hq)))
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨i,hi,hqi⟩ := hcov q hq
  simpa [hqi] using Finset.single_le_sum (nn q (ha hq)) hi

/-- The one-map estimate. Only injectivity and pointwise overlap are needed. -/
theorem charge_le_mass (hw : ∀ x ∈ t, 0 ≤ w x)
    (hD : 0 ≤ D) (hover : Overlap cell D) {g : E → E} (hg : Function.Injective g)
    (hrow : ∀ q ∈ s, u q ≤ mass t w (g '' cell q))
    {A B : Set E} (hmap : MapsTo g A B) :
    charge s cell u A ≤ D * mass t w B := by
  let a := s.filter fun q => cell q ⊆ A
  calc
    charge s cell u A = ∑ q ∈ a, u q := (Finset.sum_filter _ _).symm
    _ ≤ ∑ q ∈ a, mass t w (g '' cell q) :=
      Finset.sum_le_sum fun q hq => hrow q (Finset.mem_filter.mp hq).1
    _ ≤ D * mass t w B := by
      unfold mass
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      by_cases e : ∃ q ∈ a, x ∈ g '' cell q
      · obtain ⟨q,hq,y,hy,rfl⟩ := e
        have hB : g y ∈ B := hmap ((Finset.mem_filter.mp hq).2 hy)
        rw [Set.indicator_of_mem hB]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (hover a y) (hw _ hx))
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : y ∈ cell i
        · rw [Set.indicator_of_mem (mem_image_of_mem g h),
            Set.indicator_of_mem h, one_mul]
        · have e' : g y ∉ g '' cell i := by
            rintro ⟨z,hz,he⟩
            exact h (hg he ▸ hz)
          rw [Set.indicator_of_notMem e', Set.indicator_of_notMem h, zero_mul]
      · rw [Finset.sum_eq_zero (fun q hq => Set.indicator_of_notMem
            (fun h => e ⟨q,hq,h⟩) w)]
        apply mul_nonneg hD
        by_cases h : x ∈ B
        · rw [Set.indicator_of_mem h]
          exact hw _ hx
        · rw [Set.indicator_of_notMem h]

end Mass

end Critical.Cover
