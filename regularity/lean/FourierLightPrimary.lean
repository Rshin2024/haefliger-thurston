import FourierLightCompact
import FourierGraphColors
/-!
# The standard exterior cuts miss every lattice translate of the source ball
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
open AffinePlot AffinePlot.Stairs
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {A W T : ℝ} {p m b N : ℕ}


variable {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {x : Chain (Space ι) (p+1)}


open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired Wall.Tuples.Tensor
open Coords
variable {G : Type} [Group G] {z y : Col I G}

open Graph Localize Prefix.Phase
open scoped Diagram
variable {τ : Trace Q J} {j : J} {D : Localize.Gate ι Q.d b}


def primarySet (ι : Type) (p : ℕ) (ε : ℝ) := protect (primaryWalls ι p) ε 0

omit [DecidableEq ι] [Nonempty ι] in
lemma separated {y : Space ι} (h : project y∈primarySet ι p ε) (v : Deck ι) :
    1/8 ≤ dist y v.val := by
  obtain ⟨⟨i,j⟩,a,s,e,h⟩ := h
  change j=primary p at a
  change circle s=circle (y i) at e
  change |s-Graph.center p j| ≤ margin p ε 0 at h
  rw [a,Graph.half,margin,Nat.cast_zero,zero_mul,sub_zero] at h
  obtain ⟨k,hk⟩ := Graph.integers e
  obtain ⟨l,hl⟩ := integer_coord v i
  have b := abs_le.mp (h.trans (spaced p).small)
  by_contra! d
  rw [dist_eq_norm] at d
  have d' : |y i-v.val i|<1/8 := by
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (y-v.val) i).trans_lt d
  have w : (-1:ℝ) < ↑(k+l) ∧ (↑(k+l):ℝ) < 0 := by
    rw [Int.cast_add]
    constructor <;> linarith [abs_lt.mp d']
  have : (-1:ℤ) < k+l ∧ k+l < 0 := by exact_mod_cast w
  omega

omit [DecidableEq ι] [Nonempty ι] in
lemma quiet {y : Space ι} (h : project y∈primarySet ι p ε) {v : Lifts ι}
    (hv : v∈compact ι) : action v y=y := by
  obtain ⟨w,rfl⟩ := hv
  exact outside_copies w _ (separated h)

omit [DecidableEq ι] [Nonempty ι] in
lemma silent {g : Actual ι} (f : ∃ v∈compact ι, (torus ι).ρ v=g)
    {y : Space ι} (h : project y∈primarySet ι p ε) : g.val (project y)=project y := by
  obtain ⟨v,hv,rfl⟩ := f
  exact (descend_project v y).trans (congrArg _ (quiet h hv))

omit [DecidableEq ι] [Nonempty ι] in
lemma centered_local {l : List (Lifts ι)}
    (t : l.length=n+1) (h : last l=1) (a : Prelim.Ratios (compact ι) l) {g : Actual ι}
    (v : g∈l.map (torus ι).ρ) : ∃ u∈compact ι, (torus ι).ρ u=g := by
  obtain ⟨w,e,rfl⟩ := List.mem_map.mp v
  have he := last_mem l (List.ne_nil_of_length_pos (by omega))
  rw [h] at he
  have hw := a w e 1 he
  rw [inv_one,mul_one] at hw
  exact ⟨_,hw,rfl⟩

end Light

end HaefligerThurston.Fourier.Tower
