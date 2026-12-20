import FiniteDirect.Order
import FiniteDirect.FrameData

/-! Choosing full strings locally, including the inactive indices. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

namespace FramedCover

variable (d : FramedCover n m X)

lemma active (x : X) (i : IX m) (h : (d.w x).val i ≠ 0) : x ∈ d.U i :=
  d.support i (subset_closure h)

lemma exists_active (x : X) : ∃ i, (d.w x).val i ≠ 0 := by
  by_contra! h
  have e := (d.w x).property.2
  rw [Finset.sum_eq_zero (fun j _ => h j)] at e
  exact zero_ne_one e

def Selects (r : IX m → IX m) (x : X) : Prop :=
  ∀ i, x ∈ d.U (r i) ∧ ((d.w x).val i ≠ 0 → r i = i)

lemma choose (x : X) : ∃ r, ∀ᶠ z in 𝓝 x, d.Selects r z := by
  classical
  obtain ⟨j,hj⟩ := d.exists_active x
  let r (i : IX m) := if x ∈ d.U i then i else j
  refine ⟨r,eventually_all.mpr fun i => ?_⟩
  by_cases hi : x ∈ d.U i
  · have e : r i = i := by simp [r,hi]
    filter_upwards [(d.isOpen i).mem_nhds hi] with z hz
    exact ⟨e.symm ▸ hz, fun _ => e⟩
  · have e : r i = j := by simp [r,hi]
    have hc : x ∈ (closure {y | (d.w y).val i ≠ 0})ᶜ :=
      fun h => hi (d.support i h)
    filter_upwards [(d.isOpen j).mem_nhds (d.active x j hj),
      isClosed_closure.isOpen_compl.mem_nhds hc] with z hz he
    refine ⟨e.symm ▸ hz,fun ne => ?_⟩
    exact (he (subset_closure ne)).elim

def selected (r : IX m → IX m) (x : X) (h : d.Selects r x) : FramedString n m where
  str := ⟨(fun i => d.v (r i) x, fun i j => d.a (r i) (r j) x),
    fun i j => d.source _ _ _ (h i).1 (h j).1,
    fun i j => d.target _ _ _ (h i).1 (h j).1,
    fun i => d.identity _ _ (h i).1,
    fun i j k => d.product _ _ _ _ (h i).1 (h j).1 (h k).1⟩
  M i := d.M (r i) x
  frame i j := d.frame _ _ _ (h i).1 (h j).1

lemma selected_matches (r : IX m → IX m) (x : X) (h : d.Selects r x) :
    d.Matches x (d.selected r x h) := by
  constructor
  · intro i hi
    change d.v (r i) x = d.v i x ∧ d.M (r i) x = d.M i x
    rw [(h i).2 hi]
    exact ⟨rfl,rfl⟩
  · intro i j hi hj
    change d.a (r i) (r j) x = d.a i j x
    rw [(h i).2 hi,(h j).2 hj]

lemma matched (x : X) : ∃ s, d.Matches x s := by
  obtain ⟨r,h⟩ := d.choose x
  exact ⟨_,d.selected_matches r x h.self_of_nhds⟩

abbrev Zone (r : IX m → IX m) := {x | d.Selects r x}

def onZone (r : IX m → IX m) (x : d.Zone r) := d.selected r x x.property

lemma zone_str (r : IX m → IX m) :
    Continuous (fun x : d.Zone r => (d.onZone r x).str) := by
  apply Continuous.subtype_mk
  refine Continuous.prodMk (continuous_pi fun i => ?_)
    (continuous_pi fun i => continuous_pi fun j => ?_)
  · exact (d.cv (r i)).comp_continuous continuous_subtype_val (fun x => (x.property i).1)
  · exact (d.ca (r i) (r j)).comp_continuous continuous_subtype_val
      (fun x => ⟨(x.property i).1,(x.property j).1⟩)

lemma zone_M (r : IX m → IX m) (i : IX m) :
    Continuous (fun x : d.Zone r => (d.onZone r x).M i) :=
  (d.cM (r i)).comp_continuous continuous_subtype_val (fun x => (x.property i).1)

end FramedCover
end FiniteOrderTools.FiniteGerms
