import FiniteCritical.AllocationDefs
import FiniteCritical.AllocationMinimax
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Assignment of a family of sets to finitely many choices

For arbitrary row and point types, condition `DualBound` implies a family
of simplex weights with all pointwise finite partial loads bounded. The
compactness argument tests finitely many points at a time, so it does not
need to enumerate incidence patterns or to assume countability of the rows.
-/

namespace Critical.Allocation

variable {Q G X : Type*} [Fintype G]

private def rows (Q G : Type*) [Fintype G] : Set (Q → G → ℝ) :=
  {p | ∀ q, p q ∈ stdSimplex ℝ G}

private theorem compact_rows (Q G : Type*) [Fintype G] : IsCompact (rows Q G) :=
  isCompact_pi_infinite (s := fun _ : Q => stdSimplex ℝ G)
    (fun _ => isCompact_stdSimplex ℝ G)

private theorem convex_rows (Q G : Type*) [Fintype G] : Convex ℝ (rows Q G) := by
  intro p hp p' hp' a b ha hb hab q
  exact convex_stdSimplex ℝ G (hp q) (hp' q) ha hb hab

/-- The contribution of a finite set of rows at a point. -/
noncomputable def load (S : Q → G → Set X) (s : Finset Q) (p : Q → G → ℝ) (x : X) : ℝ :=
  ∑ q ∈ s, ∑ g, (S q g).indicator (fun _ => p q g) x

private theorem continuous_load (S : Q → G → Set X) (s : Finset Q) (x : X) :
    Continuous (fun p => load S s p x) := by
  unfold load
  refine continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun g _ => ?_
  by_cases h : x ∈ S q g
  · simp only [Set.indicator_of_mem h]
    exact (continuous_apply g).comp (continuous_apply q)
  · simp only [Set.indicator_of_notMem h]
    exact continuous_const

private theorem load_smul_add (S : Q → G → Set X) (s : Finset Q)
    (p p' : Q → G → ℝ) (a b : ℝ) (x : X) :
    load S s (a • p + b • p') x = a * load S s p x + b * load S s p' x := by
  unfold load
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g _ => ?_
  by_cases h : x ∈ S q g
  · simp only [Set.indicator_of_mem h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [Set.indicator_of_notMem h, mul_zero, add_zero]

private theorem load_mono (S : Q → G → Set X) {s t : Finset Q} (hst : s ⊆ t)
    {p : Q → G → ℝ} (hp : p ∈ rows Q G) (x : X) : load S s p x ≤ load S t p x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg hst
  intro q _ _
  exact Finset.sum_nonneg fun g _ => Set.indicator_nonneg (fun _ _ => (hp q).1 g) x

private theorem pure_load [DecidableEq G] (S : Q → G → Set X) (s : Finset Q)
    (a : Q → G) (w : X → ℝ) (x : X) :
    w x * load S s (fun q g => if a q = g then 1 else 0) x =
      ∑ q ∈ s, (S q (a q)).indicator w x := by
  rw [load, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single_of_mem (a q) (Finset.mem_univ _)]
  · by_cases hx : x ∈ S q (a q)
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · intro g _ hg
    simp [Ne.symm hg]

/-- Converse by testing an assignment against a finitely supported probability.
This confirms that the dual input has exactly the strength of (14). -/
theorem dualBound_of_assignment (S : Q → G → Set X) (θ : ℝ) (p : Q → G → ℝ)
    (hp : ∀ q g, 0 ≤ p q g) (hp1 : ∀ q, ∑ g, p q g = 1)
    (hbound : ∀ s : Finset Q, ∀ x : X,
      ∑ q ∈ s, ∑ g, (S q g).indicator (fun _ => p q g) x ≤ θ) :
    DualBound S θ := by
  intro s t w hw hw1 u _ hu
  have hrow (q : Q) (hq : q ∈ s) :
      u q ≤ ∑ x ∈ t, w x * ∑ g, (S q g).indicator (fun _ => p q g) x := by
    calc
      u q = ∑ g, p q g * u q := by rw [← Finset.sum_mul, hp1 q, one_mul]
      _ ≤ ∑ g, p q g * ∑ x ∈ t, (S q g).indicator w x :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hu q hq g) (hp q g)
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ => ?_
        by_cases hx : x ∈ S q g
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_comm]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, mul_zero]
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ x ∈ t, w x * θ := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hbound s x) (hw x hx)
    _ = θ := by rw [← Finset.sum_mul, hw1, one_mul]

variable [Nonempty G]

/-- The minimum in each row is attained by some pure choice. -/
theorem DualBound.exists_pure {S : Q → G → Set X} {θ : ℝ} (hdual : DualBound S θ)
    (s : Finset Q) (t : Finset X) (w : X → ℝ) (hw : ∀ x ∈ t, 0 ≤ w x)
    (hw1 : (∑ x ∈ t, w x) = 1) :
    ∃ a : Q → G, ∑ q ∈ s, ∑ x ∈ t, (S q (a q)).indicator w x ≤ θ := by
  classical
  let cost (q : Q) (g : G) := ∑ x ∈ t, (S q g).indicator w x
  have hmin (q : Q) := Finset.exists_min_image Finset.univ (cost q) Finset.univ_nonempty
  choose a _ ha using hmin
  refine ⟨a, hdual s t w hw hw1 (fun q => cost q (a q)) ?_
    (fun q _ g => ha q g (Finset.mem_univ _))⟩
  intro q _
  refine Finset.sum_nonneg fun x hx => ?_
  by_cases h : x ∈ S q (a q)
  · rw [Set.indicator_of_mem h]
    exact hw x hx
  · rw [Set.indicator_of_notMem h]

private theorem finite_assignment (S : Q → G → Set X) (θ : ℝ) (hdual : DualBound S θ)
    (s : Finset Q) (t : Finset X) :
    ∃ p ∈ rows Q G, ∀ x ∈ t, load S s p x ≤ θ := by
  classical
  let L (p : Q → G → ℝ) : t → ℝ := fun x => load S s p x
  let K := L '' (rows Q G)
  have hne : K.Nonempty := by
    obtain ⟨g⟩ := ‹Nonempty G›
    exact ⟨_, fun _ i => if g = i then (1 : ℝ) else 0,
      (fun _ => ite_eq_mem_stdSimplex ℝ g), rfl⟩
  have hc : IsCompact K := (compact_rows Q G).image
    (continuous_pi fun x => continuous_load S s x)
  have hv : Convex ℝ K := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ a b ha hb hab
    refine ⟨_, convex_rows Q G hp hp' ha hb hab, ?_⟩
    funext x
    exact load_smul_add S s p p' a b x
  have htest : ∀ w ∈ stdSimplex ℝ t, ∃ v ∈ K, ∑ x, w x * v x ≤ θ := by
    intro w hw
    let w' (x : X) : ℝ := if h : x ∈ t then w ⟨x,h⟩ else 0
    have he (x : t) : w' x = w x := by simp [w', x.property]
    have hw' (x : X) (hx : x ∈ t) : 0 ≤ w' x := by
      simpa only [w', dite_eq_left hx] using hw.1 ⟨x,hx⟩
    have hw'1 : (∑ x ∈ t, w' x) = 1 := by
      rw [← Finset.sum_coe_sort t w']
      simpa only [he] using hw.2
    obtain ⟨a, ha⟩ := hdual.exists_pure s t w' hw' hw'1
    let p (q : Q) (g : G) := if a q = g then (1 : ℝ) else 0
    refine ⟨L p, ⟨p, fun q => ite_eq_mem_stdSimplex ℝ (a q), rfl⟩, ?_⟩
    calc
      ∑ x, w x * L p x = ∑ x ∈ t, w' x * load S s p x := by
        rw [← Finset.sum_coe_sort t (fun x => w' x * load S s p x)]
        simp only [he, L]
      _ = ∑ x ∈ t, ∑ q ∈ s, (S q (a q)).indicator w' x :=
        Finset.sum_congr rfl fun x _ => pure_load S s a w' x
      _ ≤ θ := by rw [Finset.sum_comm]; exact ha
  obtain ⟨_, ⟨p,hp,rfl⟩, h⟩ := finite_minimax K θ hne hc hv htest
  exact ⟨p, hp, fun x hx => h ⟨x,hx⟩⟩

/-- Simultaneous assignment on arbitrary (even uncountable) row and point types.
The bound holds for every finite set of rows, even on boundaries of the sets. -/
theorem exists_assignment (S : Q → G → Set X) (θ : ℝ) (hdual : DualBound S θ) :
    ∃ p : Q → G → ℝ, (∀ q g, 0 ≤ p q g) ∧ (∀ q, ∑ g, p q g = 1) ∧
      ∀ s : Finset Q, ∀ x : X, ∑ q ∈ s, ∑ g, (S q g).indicator (fun _ => p q g) x ≤ θ := by
  classical
  let T (i : Finset Q × X) : Set (Q → G → ℝ) := {p | load S i.1 p i.2 ≤ θ}
  have hc (i : Finset Q × X) : IsClosed (T i) :=
    isClosed_le (continuous_load S i.1 i.2) continuous_const
  have hf (u : Finset (Finset Q × X)) : (rows Q G ∩ ⋂ i ∈ u, T i).Nonempty := by
    obtain ⟨p,hp,h⟩ := finite_assignment S θ hdual (u.biUnion Prod.fst) (u.image Prod.snd)
    refine ⟨p, hp, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
    have hsub : i.1 ⊆ u.biUnion Prod.fst := fun _ hq =>
      Finset.mem_biUnion.mpr ⟨i,hi,hq⟩
    exact (load_mono S hsub hp i.2).trans (h i.2 (Finset.mem_image_of_mem _ hi))
  obtain ⟨p,hp,h⟩ := (compact_rows Q G).inter_iInter_nonempty T hc hf
  exact ⟨p, fun q => (hp q).1, fun q => (hp q).2, fun s x => Set.mem_iInter.mp h (s,x)⟩

/-- The full overlap over the product of the row type and the finite choice type
is summable at each point, and the same constant bounds the sum. -/
theorem exists_assignment_tsum (S : Q → G → Set X) (θ : ℝ) (hdual : DualBound S θ) :
    ∃ p : Q → G → ℝ, (∀ q g, 0 ≤ p q g) ∧ (∀ q, ∑ g, p q g = 1) ∧
      ∀ x : X, Summable (fun i : Q × G =>
        (S i.1 i.2).indicator (fun _ => p i.1 i.2) x) ∧
        ∑' i : Q × G, (S i.1 i.2).indicator (fun _ => p i.1 i.2) x ≤ θ := by
  classical
  obtain ⟨p, hp, hp1, hbound⟩ := exists_assignment S θ hdual
  refine ⟨p, hp, hp1, fun x => ?_⟩
  let u (i : Q × G) := (S i.1 i.2).indicator (fun _ => p i.1 i.2) x
  have hu : 0 ≤ u := fun i => Set.indicator_nonneg (fun _ _ => hp i.1 i.2) x
  have hfin (s : Finset (Q × G)) : ∑ i ∈ s, u i ≤ θ := by
    have hs : s ⊆ (s.image Prod.fst) ×ˢ (Finset.univ : Finset G) :=
      fun i hi => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi, Finset.mem_univ _⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hu i)).trans ?_
    rw [Finset.sum_product]
    exact hbound (s.image Prod.fst) x
  exact ⟨summable_of_sum_le hu hfin, Real.tsum_le_of_sum_le hu hfin⟩

end Critical.Allocation
