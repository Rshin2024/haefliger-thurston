import FourierLightInitial
import TailBar
/-!
# The genuine compact source at the prescribed initial levels, with fixed occurrence width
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

variable {l : ℕ→ℕ} {S : ℕ→Set (Pieces ι)} {z : ℕ→Normal (Pieces ι)}

def Scalar (l : ℕ→ℕ) (S : ℕ→Set (Pieces ι)) :=
  ∀ r, ∀ C : ℝ, 0<C → ∀ᶠ j in atTop, ∀ g∈S j, Rapid.gauge g.val r ≤ exp (-C*(l j:ℝ))

def extended (S : ℕ→Set (Pieces ι)) := fun j => AffinePlot.Sheets.extend '' S j

def simplex (S : Set (Pieces ι)) (n : ℕ) (x : Normal (Pieces ι)) :=
  ∃ a : List (Pieces ι), a.length=n+1 ∧ Prelim.Ratios S a ∧ x=Tuples.simplex a

def original (z : ℕ→Normal (Pieces ι)) := fun j => induced (inclusion ι) (z j)

structure FamilyInput (l : ℕ→ℕ) (S : ℕ→Set (Pieces ι))
    (n m : ℕ) (z : ℕ→Normal (Pieces ι)) : Prop where
  levels : Tendsto l atTop atTop
  norms : Scalar l S
  terms : ∀ j, Terms (simplex (S j) n) m (z j)
  cycle : ∀ j, (translations _).q (Tuples.d _ (z j))=0

namespace FamilyInput

variable (v : FamilyInput l S n m z)
include v

omit [DecidableEq ι] [Nonempty ι] in
lemma small : Seed.Small l (extended S) := by
  intro r M h
  filter_upwards [v.norms r M h] with j e
  rintro _ ⟨g,hg,rfl⟩
  rw [extension_gauge];exact e _ hg

omit [DecidableEq ι] [Nonempty ι] in
lemma lifted (j : ℕ) : Terms (Seed.simplex (extended S j) n) m (original z j) := by
  apply (v.terms j).change (induced (inclusion ι))
  rintro _ ⟨a,ha,p,rfl⟩
  rw [induced_simplex]
  refine ⟨a.map AffinePlot.Sheets.extend,(List.length_map ..).trans ha,?_,?_⟩
  · intro g hg f hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
    exact ⟨_,p _ hu _ hw,by rw [map_mul,map_inv]⟩
  · rw [List.map_map];rfl

omit [DecidableEq ι] [Nonempty ι] in
lemma closed (j : ℕ) : (translations _).q (Tuples.d _ (original z j))=0 := by
  have a := congrArg (Tail.Bar.push (inclusion ι)) (v.cycle j)
  change Tail.Bar.push _ (Tail.Bar.proj _ (Tuples.d _ (z j)))=_ at a
  rw [Tail.Bar.push_proj,map_zero,←induced_chain] at a
  exact a

omit [DecidableEq ι] [Nonempty ι] in
lemma supported (j : ℕ) : Supported (original z j) n :=
  supported_of_terms (U:=extended S j) (fun _ ⟨u,_,e⟩ => ⟨u,e⟩) (v.lifted j)

theorem whole (hn : 0<n) (hd : n≤Fintype.card ι) :
    ∃ (q : Pass.Solution (Prefix.Phase.standard ι)) (r : ℕ)
      (e : Seed.Result q (Seed.tail l r) (Seed.tail (original z) r) m), q.plan.d=n ∧
    ∀ b : ℕ, ∀ ε : ℝ, 0<ε →
      ∃ R : Gauge.Rates, R.small≤ε ∧ ∀ d : ℝ, 0<d → ∀ᶠ j in atTop,
      ∃ h : Prepared (e.input.entry j).trace R q.plan.d b,
        ((at_entry e j h).control (e.bounds j)).Pass 0 m (Localize.totalPrice e.input.trace j) ∧
        (∀ i, Gauge.shrink e.input.trace (j,i)≤d) ∧ e.levels.ρ (Tower.start j)=l (j+r) := by
  obtain ⟨q,a,u⟩ := Seed.arrays ι _ hn hd
  obtain ⟨r,⟨e⟩⟩ := u _ _ v.levels _ v.small _ v.lifted v.closed
  refine ⟨q,r,e,a,fun b _ h => simultaneous_start e (by omega) ?_ b h⟩
  rw [a]
  exact Eventually.of_forall (fun j => v.supported (j+r))

end FamilyInput
end Light

end HaefligerThurston.Fourier.Tower
