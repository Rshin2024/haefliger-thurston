import Orbit.VTruncDef
import Orbit.VTruncLink
import Orbit.VSparse
import Orbit.VMass
import Orbit.VRow

/-! Bounded truncations on countable orbit classes. The finite propagation
and coefficient bounds are independent of the anchor. -/

noncomputable section
namespace HTOrbit.V
open Filter MeasureTheory
open scoped Classical Topology

namespace Trunc

private theorem row_zero {ι κ : Type} (U : H ι →L[ℝ] H κ) (a : κ)
    (h : ∀ b, entry U a b = 0) (w : H ι) : U w a = 0 := by
  have hz : (ContinuousLinearMap.adjoint U) (δ a) = 0 := by
    apply lp.ext
    funext b
    change entry (ContinuousLinearMap.adjoint U) b a = 0
    rw [adj_entry, h]
  rw [← δ_inner, ← ContinuousLinearMap.adjoint_inner_left, hz, inner_zero_left]

variable {G J : Type} [Group G] [Countable G] [Countable J]
    (s : Space G) (K : J → s.X → G → ℝ) (S : Set s.X) (E : J → Set s.X)

private def keep (m : ℕ) (x : s.X) (j : J) (a b : s.O x) : Prop :=
  s.T a.val x ∈ E j ∧ s.T b.val x ∈ S ∧ j ∈ stage J m ∧ Link s m x a b ∧
    |s.kernel K j x a b| ≤ (m : ℝ)

private def cut (m : ℕ) (x : s.X) (k : J × s.O x) (b : s.O x) : ℝ :=
  if keep s K S E m x k.1 k.2 b then s.kernel K k.1 x k.2 b else 0

private theorem cut_op (m : ℕ) (x : s.X) :
    ∃ U : H (s.O x) →L[ℝ] H (J × s.O x),
      (∀ j a b, entry U (j,a) b = cut s K S E m x (j,a) b) ∧
      ‖U‖ ≤ (stage J m).card * ((stage G m).card : ℝ) * m := by
  apply sparse_op (s.ρ x) (stage G m) (stage J m) _ m (by positivity)
  · intro j a b
    unfold cut
    split
    · exact ‹keep s K S E m x j a b›.2.2.2.2
    · rw [_root_.abs_zero]
      positivity
  · intro j a b he
    have hh : keep s K S E m x j a b := by
      by_contra h
      exact he (ite_eq_right h)
    exact ⟨hh.2.2.1, hh.2.2.2.1⟩

private theorem cut_limit (x : s.X) (j : J) (a b : s.O x)
    (ha : s.T a.val x ∈ E j) (hb : s.T b.val x ∈ S) :
    Tendsto (fun m => cut s K S E m x (j,a) b) atTop
      (𝓝 (s.kernel K j x a b)) := by
  have hg : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventual_stage j, eventual_link s x a b,
    hg.eventually (eventually_ge_atTop |s.kernel K j x a b|)] with m hj hl hm
  exact (ite_eq_left (show keep s K S E m x j a b from ⟨ha,hb,hj,hl,hm⟩)).symm

private theorem cut_abs (m : ℕ) (x : s.X) (j : J) (a b : s.O x) :
    |cut s K S E m x (j,a) b| ≤ |s.kernel K j x a b| := by
  unfold cut
  split
  · exact le_rfl
  · rw [_root_.abs_zero]
    exact abs_nonneg _

private theorem cut_meas (h : Rows s K) (hS : MeasurableSet S) (hE : ∀ j, MeasurableSet (E j))
    (m : ℕ) (j : J) (a b : G) :
    Measurable (fun x => cut s K S E m x (j, s.rep x a) (s.rep x b)) := by
  have hk := h.kernel_meas j a b
  have hm : MeasurableSet {x : s.X | j ∈ stage J m} := by
    by_cases hj : j ∈ stage J m <;> simp [hj]
  have hkeep : MeasurableSet {x | keep s K S E m x j (s.rep x a) (s.rep x b)} := by
    simp only [keep, s.tie_T (s.rep_tie _ _)]
    exact ((s.preserve a).measurable (hE j)).inter
      (((s.preserve b).measurable hS).inter (hm.inter ((link_meas s m a b).inter
        (measurableSet_le (continuous_abs.measurable.comp hk) measurable_const))))
  exact Measurable.ite hkeep hk measurable_const

private theorem cut_reb (h : Rows s K) (m : ℕ) (x : s.X) (g : G) (j : J) (a b : s.O x) :
    cut s K S E m (s.T g x) (j, s.reb x g a) (s.reb x g b) = cut s K S E m x (j,a) b := by
  simp only [cut, keep, s.reb_T, link_reb, h.kernel_reb]
  split_ifs with hh
  · exact (ite_eq_left hh).symm
  · exact (ite_eq_right hh).symm

end Trunc

open HTOrbit.V.Trunc

/-- The growing finite matrices used to select the column. Each retained
entry eventually has its exact kernel value on the specified row and column. -/
def trunc {G J : Type} [Group G] [Countable G] [Countable J]
    (s : Space G) (K : J → s.X → G → ℝ) (h : Rows s K)
    {S : Set s.X} (hS : MeasurableSet S) (E : J → Set s.X)
    (hE : ∀ j, MeasurableSet (E j)) : Trunc s K S E := by
  choose B hB hnorm using fun m x => cut_op s K S E m x
  refine {
    B := B
    R := fun m => max 1 ((stage J m).card * ((stage G m).card : ℝ) * m)
    ge := fun _ => le_max_left ..
    norm := fun m x => (hnorm m x).trans (le_max_right ..)
    compat := ?_
    col := ?_
    row := ?_
    lim := ?_
    abs := ?_
  }
  · intro m
    constructor
    · intro j a b
      simp only [hB]
      exact cut_meas s K S E h hS hE m j a b
    · intro x g j a b
      rw [hB, hB]
      exact cut_reb s K S E h m x g j a b
  · intro m x b hb
    apply lp.ext
    funext k
    obtain ⟨j,a⟩ := k
    change entry (B m x) (j,a) b = 0
    rw [hB]
    exact ite_eq_right (fun hk => hb hk.2.1)
  · intro m x w j a ha
    apply row_zero
    intro b
    rw [hB]
    exact ite_eq_right (fun hk => ha hk.1)
  · intro x j a b ha hb
    simp only [hB]
    exact cut_limit s K S E x j a b ha hb
  · intro m x j a b
    rw [hB]
    exact cut_abs s K S E m x j a b

end HTOrbit.V
