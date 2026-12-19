import FourierGaugeArray
/-!
# Each actual signed coefficient admits a smooth periodic realization
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus Prefix.Phase
open scoped Diagram Topology ContDiff NNReal Classical

variable {ι X Y : Type} [Fintype ι] {n m k j r K : ℕ}
  {a b c d ε : ℝ} {A B : ℕ → ℝ} {g h f v : Lifts ι}
  {S : Set (Space ι)} {R T : Rates} {γ : Setup ι} {p q u v' : Actual ι}

open Tower
variable {J : Type} [DecidableEq ι] [Nonempty ι]
  {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
  {z : Row J} {τ : Trace Q J}

open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples

abbrev Tag (ι : Type) [Fintype ι] := Diagram.Chains (Diagram.Torus.actionOf ι)

def Realized (τ : Trace Q J) (z : Row J) (S : Set (Space ι)) (a : Tag ι) :=
  ∃ (X : Type) (F : Plots ι X) (n : ℕ) (v : Fin (n+1)→X) (w : Point n→Lifts ι),
    n≤2^Diagram.diagramRate Q.p ∧ Realizes F v S (final τ) (shrink τ z) w ∧
      a = Diagram.draw F (simplex (List.ofFn v))

lemma list_of_length {X : Type} {v : List X} (e : v.length=n+1) :
    ∃ u : Fin (n+1) → X, v=List.ofFn u := by
  rw [←e]
  exact ⟨v.get,(List.ofFn_get _).symm⟩

lemma realize_atom {a : Tag ι} {M : ℕ}
    (u : (controlled τ z S).atom (Wall.Tuples.poly M) (Diagram.diagramRate Q.p) a) :
    Realized τ z S a := by
  obtain ⟨X,F,_,n,h,d,⟨x,hx,_,rfl⟩,rfl⟩ := u
  obtain ⟨v,hv⟩ := list_of_length hx
  obtain ⟨w,e⟩ := read h v
  exact ⟨X,F,n,v,w,d,e,by rw [hv]⟩

def cost (τ : Trace Q J) (z : Row J) :=
  Wall.Tuples.allowance (Diagram.bound τ z) (Diagram.diagramRate Q.p)

def ListBound {I : Type} (τ : Trace Q J) (z : Row J) (S : Set (Space ι))
    (U : Set I) (x : I →₀ Tag ι) :=
  Terms (fun y => ∃ i∈U, ∃ a, Realized τ z S a ∧ y=Finsupp.single i a) (cost τ z) x

lemma realize_terms {I : Type} {U : Set I} {x : I →₀ Tag ι}
    (u : (controlled τ z S).result U (Diagram.bound τ z) Q.p x) :
    ListBound τ z S U x :=
  u.relax (by rintro _ ⟨i,a,hi,h,rfl⟩;exact ⟨_,hi,_,realize_atom h,rfl⟩)

variable (visible : Charted τ (Diagram.diagramRate Q.p))
include visible

theorem row {i : (τ.frame z).index} (hi : i∈Diagram.labels (τ.frame z) S) :
    ListBound τ z S (Diagram.labels (τ.frame z) S)
      ((Diagram.liftModule (Diagram.Torus.style ι) (τ.frame z).X).row i) :=
  realize_terms (Diagram.controlled_row (controlled τ z S) (adjacent visible z S).1 hi)

theorem arrow {i : (τ.frame (Tower.succ z)).index}
    (hi : i∈Diagram.labels (τ.frame (Tower.succ z)) S) :
    ListBound τ z S (Diagram.labels (τ.frame z) S)
      ((Diagram.liftMap (Diagram.Torus.style ι) (Diagram.next (τ.path z.1) z.2).F).row i) :=
  realize_terms (Diagram.controlled_arrow (controlled τ z S) (adjacent visible z S).1
    (adjacent visible z S).2 hi)

theorem cycle (z : Row J) :
    ListBound τ z ∅ (Diagram.labels (τ.frame z) ∅)
      (Diagram.liftZ (Diagram.Torus.style ι) (τ.frame z).X Q.d (τ.frame z).chain) :=
  realize_terms (Diagram.controlled_cycle (controlled τ z ∅) (adjacent visible z ∅).1)

theorem link (z : Row J) :
    ListBound τ z ∅ (Diagram.labels (τ.frame z) ∅)
      (Diagram.liftB (Diagram.Torus.style ι) (Diagram.next (τ.path z.1) z.2).F
        Q.d (τ.frame (Tower.succ z)).chain (τ.frame z).chain (Diagram.next (τ.path z.1) z.2).b) :=
  realize_terms (Diagram.controlled_link (controlled τ z ∅) (adjacent visible z ∅).1
    (adjacent visible z ∅).2)

end HaefligerThurston.Fourier.Gauge
