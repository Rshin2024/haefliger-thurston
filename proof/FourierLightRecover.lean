import FourierLightVertex
import FourierLightResident
import ThinPlotIso
/-!
# Exact recovery of compressed thin source vertices and the literal marked input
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

open Tail.Bar
variable {G H : Type} [Group G] [Group H] {l : ℕ→ℕ}

namespace Samples
variable {P : Finset G} {u : ℕ→G→H}

variable {a : ℕ→G→Pieces ι}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ→G→Rapid.Diff E} {e : E ≃L[ℝ] Space ι}

open ThinArray
variable {D B : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {α β γ : Weight ℕ}


omit [DecidableEq ι] [Nonempty ι] in
lemma recover (x : Normal (Pieces ι)) :
    AffinePlot.Stairs.send (undo (inclusion ι)) (proj _ (induced (inclusion ι) x)) =
      proj _ (induced (localGroup ι).subtype x) := by
  induction x using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init u l =>
    obtain ⟨v,a⟩ := Gauge.list_of_length (show (u::l).length=l.length+1 from List.length_cons)
    rw [a,induced_simplex,induced_simplex,List.map_ofFn,List.map_ofFn]
    exact send_inverse _ (inclusion ι) (undo_on _ (Light.injective ι)) v

variable {s : Placement.Linear.Initial.Stage α β γ} {x : ThinArray.Chains γ D B n}

omit [DecidableEq ι] [Nonempty ι] in
theorem Placement.recovers (a : Placement ι s.level (expansion γ) (ThinArray.read n x) n) :
    ∀ᶠ j in atTop,
      AffinePlot.Stairs.send (undo (inclusion ι)) (proj _ (Light.original a.rows j)) =
        Tail.Bar.push (chart a.e γ (j+a.r)) (proj _ (raw x (j+a.r))) := by
  filter_upwards [a.vertex s] with j h
  rw [Light.original,recover]
  exact h

omit [DecidableEq ι] [Nonempty ι] in
theorem stage_input (s : Placement.Linear.Initial.Stage α β γ)
    (d : (D×B) ≃L[ℝ] Space ι)
    (x : ThinArray.Chains γ D B (p+1)) (hx : ThinArray.boundary p x=0) :
    Nonempty (Placement ι s.level (expansion γ) (ThinArray.read (p+1) x) (p+1)) :=
  (prescribed D B s).place d (read_grade x) (by rw [ThinArray.read_boundary,hx,map_zero])

omit [DecidableEq ι] [Nonempty ι] in
theorem cycle_input (s : Placement.Linear.Initial.Stage α β γ)
    (d : (D×B) ≃L[ℝ] Space ι) (x : (Placement.Linear.family γ D B).complex.cycles (p+1)) :
    let v := (Placement.Linear.family γ D B).extract (p+1) x.val
    Nonempty (Placement ι s.level (expansion γ) (ThinArray.read (p+1) v) (p+1)) := by
  let M := Placement.Linear.family γ D B
  let v := M.extract (p+1) x.val
  have e : M.insert (p+1) v=x.val := Placement.Linear.Model.insert_extract
    (M.grade_le _ x.property.1)
  have hv : M.bd p v=0 := by
    apply M.insert_injective p
    rw [Placement.Linear.Model.insert_bd,e,map_zero]
    exact x.property.2
  exact stage_input s d v hv

end Samples
end Light

end HaefligerThurston.Fourier.Tower
