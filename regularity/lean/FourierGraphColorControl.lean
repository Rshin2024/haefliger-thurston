import FourierGraphColorShuffles
/-!
# The controlled diagram outputs are genuine coefficients on the colors
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open HaefligerThurston.Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

namespace Color
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Diagram.Grid
open scoped Diagram Classical
variable {κ κ' : Type} {E V W : Set (Ω ι)}

variable {z : Cycle ι κ} {F H : Palette ι κ (Fin (n+1))}

variable {R : Gauge.Rates} {L : Set (Space ι)} {Γ : Gauge.Setup ι}

lemma pull {F : Gauge.Plots ι X} {q : Fin (n+1)→X} {u : Fin (m+1)→Fin (n+1)}
    {w : Point m→Lifts ι} (e : Gauge.Realizes F (q ∘ u) L R d w) :
    Gauge.Realizes (F.pull q) u L R d w :=
  ⟨e.tracks,e.vertex,e.smooth,e.small,e.forward,e.reverse,e.commutes,e.variation,e.normalized⟩

variable [DecidableEq ι] [Nonempty ι]

theorem from_control {F : Gauge.Plots ι X} (a : Γ.control.ok k F) (e : k≤Γ.cutoff)
    (q : Fin (n+1)→X) :
    Coefficient Γ.sym (Γ.rates k) Γ.scale (Γ.rates k).small n
      (Diagram.draw F (simplex (List.ofFn q))) := by
  obtain ⟨w,h,_⟩ := actual_tight e a q
  have g := recover_plot h.tracks
  refine ⟨torusFamily w,⟨fun m u => ?_⟩,?_⟩
  · obtain ⟨z,p,f⟩ := actual_tight e a (q ∘ u)
    rw [g]
    exact ⟨z,pull p,f⟩
  · rw [g,Diagram.draw_pull,induced_simplex,Graph.whole,Diagram.whole,List.map_ofFn,Function.comp_id]

def costs (Γ : Gauge.Setup ι) (k : ℕ) (x : Diagram.Chains (act ι)) :=
  ∃ n ≤ 2^k, Coefficient Γ.sym (Γ.rates k) Γ.scale (Γ.rates k).small n x

theorem atom_control {b : Diagram.Chains (act ι)} {M : ℕ}
    (a : Γ.control.atom (Wall.Tuples.poly M) k b)
    (e : k≤Γ.cutoff) : costs Γ k b := by
  obtain ⟨X,F,_,n,h,h₀,⟨l,hl,_,rfl⟩,rfl⟩ := a
  obtain ⟨v,rfl⟩ := Gauge.list_of_length hl
  exact ⟨n,h₀,from_control h e v⟩

theorem result {I : Type} {M p : ℕ} {U : Set I} {z : I →₀ Diagram.Chains (act ι)}
    (u : Γ.control.result U M p z) (e : Diagram.diagramRate p ≤ Γ.cutoff) :
    Terms (fun y => ∃ i∈U, ∃ x, costs Γ (Diagram.diagramRate p) x ∧ y=Finsupp.single i x)
      (Wall.Tuples.allowance M (Diagram.diagramRate p)) z :=
  u.relax (by rintro _ ⟨i,x,hi,hx,rfl⟩;exact ⟨i,hi,x,atom_control hx e,rfl⟩)

end Color

end HaefligerThurston.Fourier.Graph
