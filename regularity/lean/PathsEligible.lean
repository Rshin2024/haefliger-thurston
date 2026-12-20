import PathsOutputBoundary
import PathsFramePairs

/-!
# Geometry on all admissible horizontal keys

The same assertions hold after arbitrary successive horizontal
events. They use no hypothesis about the new vertical coefficients.
-/

noncomputable section
namespace HaefligerThurston.Paths.Run
open Wall Refinement Refinement.Tuples Fourier Fourier.Tower Smooth Sheets Assembly.Frame
open Assembly.Prism
open scoped Classical Diagram RealInnerProductSpace

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {ν : J} {t m a : ℕ} {R : Gauge.Rates}
  {x : Normal (Actual ι)} (Z : Run τ L ν t R m a x)

def low (q : Z.Key) := L.weight.val (ν,Z.level q-Slot.windowSize Q.d)
def high (q : Z.Key) := L.weight.val (ν,Z.level q+Slot.windowSize Q.d)
def subspace (q : Z.Key) := Spectrum.block q.2.1
def label (q : Z.Key) := Z.source.chart.label (Launch.owner q)
def compress (q : Z.Key) := Spectrum.frame q.2.1
def flags (q : Z.Key) := Z.source.flags (Launch.owner q)

lemma label_cuts (q : Z.Key) : (Z.label q).Protected Set.univ := Z.source.covers _
lemma label_flags (q : Z.Key) (i : ι) (e : i∈Z.flags q) : i ∈ (Z.label q).reserved :=
  Z.source.reserve _ _ e
lemma label_axes (q : Z.Key) : Adjust.ComesFrom τ ν (Z.level q) (Z.label q) :=
  Z.source.inherited _
lemma start_eligible : Z.Eligible Z.start := by
  have cfg := Launch.frame_data Z.source.chart (Adjust.levels τ L ν) Z.dimension
  have e := (Manual.letters ι).root_allowed cfg (Q.d+1) Z.source.matrix.bottom
  exact ⟨⟨by simp [start],e.1,e.2.1⟩,Nat.zero_le _,.inr Z.source.matrix.bottom,trivial,e.2.2⟩

lemma comparable (q : Z.Key) :
    Z.high q ≤ Weight.factor b ^ (2*Slot.windowSize Q.d) * Z.low q :=
  (L.monotone (growth Q) ν (show Z.level q+Slot.windowSize Q.d ≤
    Z.level q-Slot.windowSize Q.d+2*Slot.windowSize Q.d by omega)).trans
      (Weight.later L (growth Q) (ν,Z.level q-Slot.windowSize Q.d) _)

namespace Eligible
variable {Z} {q u : Z.Key} {k : Manual.Symbol ι} (e : Z.Eligible q)
include e

lemma geometry :
    ∃ (xs : List Z.source.matrix.Index) (lo hi : ℝ), xs.length ≤ Q.d+2 ∧
      Z.low q ≤ lo ∧ hi ≤ Z.high q ∧
      (∀ j ∈ xs, Launch.space Z.source.chart j = (Z.source.chart.label j).directions ∧
        Near (Slot.windowSize Q.d) (Z.level q) (Z.source.matrix.stage j)) ∧
      Ordered (Spectrum.EdgeData (Launch.space Z.source.chart) xs lo hi) (vertices q.2) := by
  let s := Adjust.levels τ L ν
  let lev := s.levels Z.source.matrix.stage
  have cfg := Launch.frame_data Z.source.chart s Z.dimension
  obtain ⟨p,t,y,d,r,wit⟩ := (Manual.letters ι).witness_geometry cfg e.witness
  have t' : ∀ j ∈ vertices p, Launch.live Z.source.chart j ∨ Z.source.matrix.h j=0 := by
    clear y d r wit
    induction t with
    | start a =>
      intro j h
      obtain rfl := List.mem_singleton.mp h
      exact .inr a
    | next a _ _ ih =>
      intro j h
      rcases List.mem_cons.mp h with rfl|u
      · exact .inl ((Launch.closed Z.source.chart).active a)
      exact ih _ u
  have w := r q.2.1 List.mem_cons_self
  change Near (1*(Q.d+1)) (Z.source.matrix.stage p.1) (Z.level q) at w
  refine ⟨vertices p,↑(lev.low (Q.d+1) p.1),↑(lev.high (Q.d+1) p.1),?_,?_,?_,?_,wit⟩
  · rw [vertices,List.length_cons,List.length_map];omega
  · apply L.monotone (growth Q) ν
    change Z.level q-Slot.windowSize Q.d ≤ Z.source.matrix.stage p.1-1*(Q.d+1)
    unfold Slot.windowSize;unfold Near at w;omega
  · apply L.monotone (growth Q) ν
    change Z.source.matrix.stage p.1+1*(Q.d+1) ≤ Z.level q+Slot.windowSize Q.d
    unfold Slot.windowSize;unfold Near at w;omega
  intro j hj
  refine ⟨ite_eq_left (t' j hj),?_⟩
  have c := t.nearby cfg.nearby y j hj
  change Near (1*(Q.d+1)) (Z.source.matrix.stage p.1) (Z.source.matrix.stage j) at c
  exact (w.symm.join c).widen (by unfold Slot.windowSize;omega)

lemma nonzero : Z.subspace q ≠ ⊥ := by
  obtain ⟨_,_,_,_,_,_,_,v⟩ := e.geometry
  exact (v.same q.2.1 List.mem_cons_self).start.nonzero
    (Launch.frame_data Z.source.chart (Adjust.levels τ L ν) Z.dimension).available

lemma permitted : Z.subspace q ≤ (Z.label q).directions := by
  obtain ⟨_,_,_,_,_,_,_,v⟩ := e.geometry
  have a := (v.same q.2.1 List.mem_cons_self).start.allowed
  rw [e.placed (y:=q.2.1) List.mem_cons_self] at a
  exact a

lemma rational_flag :
    ∃ j, Z.subspace q = (Z.source.chart.label j).directions ∧
      Near (Slot.windowSize Q.d) (Z.level q) (Z.source.matrix.stage j) := by
  obtain ⟨_,_,_,_,_,_,w,v⟩ := e.geometry
  obtain ⟨j,h,b⟩ := List.mem_map.mp (v.same q.2.1 List.mem_cons_self).start.listed
  exact ⟨j,b.symm.trans (w j h).1,(w j h).2⟩

end Eligible
end HaefligerThurston.Paths.Run
