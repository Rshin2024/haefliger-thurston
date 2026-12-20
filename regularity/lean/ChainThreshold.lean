import ChainEnvelope

/-! All smallness requirements for cut fragmentation are finite.
The derivative envelope is chosen before the smallness threshold. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Diagram.Grid Smooth AffinePlot AffinePlot.Sheets Rapid
open Wall Refinement Refinement.Tuples
open scoped Diagram Classical ContDiff
variable {ι I J X Y : Type} [Fintype ι] {n m k a r : ℕ} {c d ε : ℝ}
    {S : Set (Space ι)} {R : Gauge.Rates} {F : Gauge.Plots ι X}
    {g : Point n → Lifts ι} {v : Fin (n+1) → X} {A B : ℕ → ℝ}
    {y : Gauge.Tag ι} {z : Graph.Chains ι}

variable {p t j q : ℕ}
open scoped BigOperators

structure ReadyAt (ι : Type) [Fintype ι] (R : Gauge.Rates) (p t : ℕ) (d : ℝ) : Prop where
  small : ∀ k≤t, Suitable d (envelope ι R p k)
  allowed : ∀ k≤t, ∀ i : ι, ∀ n≤p+2, ∀ m≤p+2,
    Graph.Ready d (envelope ι R p k) (graphCost p i n m)

lemma ReadyAt.lower (e : ReadyAt ι R p t d) (b : c ≤ d) (l : 0≤c) :
    ReadyAt ι R p t c where
  small k h := by
    have w := e.small k h
    exact ⟨l,b.trans w.unit,w.cost,(mul_le_mul_of_nonneg_right b (w.cost _)).trans w.base⟩
  allowed k h i n hn m hm := by
    have w := e.allowed k h i n hn m hm
    exact ⟨w.ha,w.hb,l,b.trans w.hu,(mul_le_mul_of_nonneg_right b (w.ha _)).trans w.input,
      (mul_le_mul_of_nonneg_right b (w.inverse_nn _)).trans w.composed⟩

open Filter
open scoped Topology

lemma eventually_suitable (A : ℕ → ℝ) (b : ∀ r, 0 ≤ A r) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, Suitable d A := by
  have h : Tendsto (fun d : ℝ => d * A 1) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const (A 1))
      (s:=Set.Ioi (0:ℝ)) (a:=0))
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    h.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with d a e t
  exact ⟨le_of_lt a,le_of_lt e,b,t⟩

theorem threshold (ι : Type) [Fintype ι] (R : Gauge.Rates) (p t : ℕ) :
    ∃ d, 0<d ∧ ReadyAt ι R p t d := by
  have v : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ k : Fin (t+1), Suitable d (envelope ι R p k.val) :=
    eventually_all.mpr fun k => eventually_suitable _ (positive ι R p k.val)
  have h : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ k : Fin (t+1), ∀ i : ι, ∀ n m : Fin (p+3),
      Graph.Ready d (envelope ι R p k.val) (graphCost p i n.val m.val) := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro n
    apply eventually_all.mpr
    intro m
    have u := positive ι R p k.val
    have a := Graph.price_nn ((spaced p).valid i) n.val m.val
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (gt_mem_nhds (Graph.threshold_pos u a))] with d j b
    exact Graph.ready u a (le_of_lt j) (le_of_lt b)
  obtain ⟨d,⟨hd,f,g⟩⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d from self_mem_nhdsWithin).and
    (v.and h)).exists
  exact ⟨d,hd,fun k hk => f ⟨k,Nat.lt_succ_of_le hk⟩,
    fun k hk i n hn m hm => g ⟨k,Nat.lt_succ_of_le hk⟩ i
      ⟨n,Nat.lt_succ_of_le hn⟩ ⟨m,Nat.lt_succ_of_le hm⟩⟩

end HaefligerThurston.Localize
