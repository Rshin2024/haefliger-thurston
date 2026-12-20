import FiniteDirect.RecoveryScaleMovie

/-!
# From the spatial center to the closed cube

The extension on individual center labels need not be a simplicial map at
any one positive scale. For every fixed chain its boundary is respected on
a right neighborhood of zero, since there are only finitely many faces to test.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery

open FiniteTransport FiniteTransport.Box Filter
open FiniteOrderTools Strip Finsupp
open scoped Topology

variable {n k N : ℕ}

namespace Scale

/-- The free linear extension makes cancellation of identical center labels exact. -/
def extend (c : ℝ) (n k : ℕ) : (obj (center n)).Ch k →ₗ[ℤ] (obj (unitRegion n)).Ch k :=
  linearCombination ℤ (fun u => (obj (unitRegion n)).gen (enlarge c u))

lemma extend_gen (c : ℝ) (u : Cell n k) :
    extend c n k ((obj (center n)).gen u) = (obj (unitRegion n)).gen (enlarge c u) := by
  erw [extend,Obj.gen,linearCombination_single,one_smul]

lemma eventually_boundary_gen (u : Cell n (k+1)) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ),
      (obj (unitRegion n)).d k (extend c n (k+1) ((obj (center n)).gen u)) =
        extend c n k ((obj (center n)).d k ((obj (center n)).gen u)) := by
  have all : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i : Fin (k+2),
      pull i.succAbove (enlarge c u) = enlarge c (pull i.succAbove u) :=
    eventually_all.mpr (fun i => eventually_pull i.succAbove u)
  filter_upwards [all] with c hc
  erw [extend_gen, Obj.d_gen, Obj.d_gen, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [map_zsmul, extend_gen]
  exact congrArg (fun v : Cube n k => (-1:ℤ)^i.val • (obj (unitRegion n)).gen v) (hc i)

theorem eventually_boundary (w : (obj (center n)).Ch (k+1)) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ),
      (obj (unitRegion n)).d k (extend c n (k+1) w) =
        extend c n k ((obj (center n)).d k w) := by
  have hall : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ u ∈ w.support,
      (obj (unitRegion n)).d k (extend c n (k+1) ((obj (center n)).gen u)) =
        extend c n k ((obj (center n)).d k ((obj (center n)).gen u)) :=
    w.support.finite_toSet.eventually_all.mpr fun u _ => eventually_boundary_gen u
  filter_upwards [hall] with c hc
  exact Obj.on_support (((obj (unitRegion n)).d k).comp (extend c n (k+1)))
    ((extend c n k).comp ((obj (center n)).d k)) w hc

theorem eventually_restrict (z : (obj (unitRegion n)).Ch k) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (hc : 0 < c) (h1 : c ≤ 1),
      extend c n k ((atCenter n).map.push k z) = (shrinkMap n hc h1).push k z := by
  have hall : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ u ∈ z.support, ∀ (hc : 0 < c) (h1 : c ≤ 1),
      enlarge c ((atCenter n).proj u) = shrink hc h1 u :=
    z.support.finite_toSet.eventually_all.mpr fun u _ => eventually_shrink u
  filter_upwards [hall] with c h
  intro hc h1
  apply Obj.on_support ((extend c n k).comp ((atCenter n).map.push k))
    ((shrinkMap n hc h1).push k) z
  intro u hu
  rw [LinearMap.comp_apply, Map.push_gen, Map.push_gen]
  exact (extend_gen c ((atCenter n).proj (k:=k) u)).trans
    (congrArg (fun v : Cube n k => (obj (unitRegion n)).gen v) (h u hu hc h1))

/-- An actual center primitive yields a cube primitive, preserving all integral
multiplicities. Only the input needs the spatial homothety prism. -/
theorem lift_boundary (z : (obj (unitRegion n)).Ch (k+1))
    (hz : (obj (unitRegion n)).d k z = 0)
    (w : (obj (center n)).Ch (k+2))
    (hw : (obj (center n)).d (k+1) w = (atCenter n).map.push (k+1) z) :
    ∃ y : (obj (unitRegion n)).Ch (k+2), (obj (unitRegion n)).d (k+1) y = z := by
  have range : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧ c ≤ 1 :=
    (show ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c from self_mem_nhdsWithin).and
      ((show ∀ᶠ c in 𝓝 (0 : ℝ), c ≤ 1 from ge_mem_nhds zero_lt_one).filter_mono
        nhdsWithin_le_nhds)
  obtain ⟨c,⟨hc,h1⟩,hd,he⟩ :=
    (range.and ((eventually_boundary w).and (eventually_restrict z))).exists
  obtain ⟨t,ht⟩ := prism hc h1 z hz
  refine ⟨extend c n (k+2) w - t, ?_⟩
  rw [map_sub,hd,hw,he hc h1,ht,sub_sub_cancel]

end Scale

/-- Positive integral acyclicity at the origin implies the same range over
the whole unit cube at the given positive finite differentiability order. -/
theorem acyclic_unit (h : Strip.Acyclic (Box.obj (center n)) N) :
    Strip.Acyclic (Box.obj (unitRegion n)) N := by
  intro p hp z hz
  have he := (Scale.atCenter n).map.d_push z
  rw [hz, map_zero] at he
  obtain ⟨w, hw⟩ := h p hp _ he
  exact Scale.lift_boundary z hz w hw

end FiniteDirect.Recovery

