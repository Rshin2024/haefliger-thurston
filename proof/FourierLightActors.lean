import FourierLightDisplay
import FourierGaugeDiagram
/-!
# The exact actor hypotheses in every actual row, comparison, cycle and link
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
variable {j : J} {q z : Row Unit} {u : Light Q J}

open Gauge Rapid
variable {S : Set (Space ι)} {p a : Actual ι}

open scoped Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {τ : Trace Q Unit} {N b : ℕ} {R : Gauge.Rates}


def Controlled (D : Localize.Gate ι N b) (τ : Trace Q Unit) (q : Row Unit)
    (S : Set (Space ι)) (V : Set I) (x : I →₀ Gauge.Tag ι) :=
  Terms (fun y => ∃ i∈V, ∃ n a, D.moves q.2 S n a ∧ y=Finsupp.single i a)
    (Gauge.cost τ q) x

namespace Prepared
variable (h : Prepared τ R N b)

lemma result {γ : Gauge.Setup ι} {V : Set I} {x : I →₀ Gauge.Tag ι}
    (he : Diagram.diagramRate Q.p≤γ.cutoff) (hs : γ.sym=S)
    (hd : γ.scale=shrink τ q) (hr : γ.rates (Diagram.diagramRate Q.p)=R)
    (hx : γ.control.result V (Diagram.bound τ q) Q.p x) :
    Controlled h.gate τ q S V x := by
  have e : (γ.rates (Diagram.diagramRate Q.p)).small ≤ Localize.tolerance N b :=
    hr.symm ▸ h.tight
  apply hx.relax
  rintro _ ⟨i,a,hi,⟨X,F,_,n,w,_,⟨l,hl,_,rfl⟩,rfl⟩,rfl⟩
  have z := Localize.certify he e w hl
  rw [hs,hd,hr] at z
  exact ⟨i,hi,n,_,z,rfl⟩

theorem rows (q : Row Unit) (S : Set (Space ι)) (i : (τ.frame q).index)
    (e : i ∈ Diagram.labels (τ.frame q) S) :
    Controlled h.gate τ q S (Diagram.labels (τ.frame q) S)
      (((Diagram.ladder (τ.path q.1)).matrix q.2).row i) := by
  obtain ⟨γ,a,b,c,d,u,_⟩ := h.live q S
  exact h.result a b c d (Diagram.controlled_row γ.control u e)

theorem arrows (q : Row Unit) (S : Set (Space ι)) (i : (τ.frame (Tower.succ q)).index)
    (e : i ∈ Diagram.labels (τ.frame (Tower.succ q)) S) :
    Controlled h.gate τ q S (Diagram.labels (τ.frame q) S)
      (((Diagram.ladder (τ.path q.1)).arrow q.2).row i) := by
  obtain ⟨γ,a,b,c,d,u,v⟩ := h.live q S
  exact h.result a b c d (Diagram.controlled_arrow γ.control u v e)

theorem cycles (q : Row Unit) :
    Controlled h.gate τ q ∅ (Diagram.labels (τ.frame q) ∅)
      ((Diagram.records (τ.path q.1)).cycle q.2) := by
  obtain ⟨γ,a,b,c,d,u,_⟩ := h.live q ∅
  exact h.result a b c d (Diagram.controlled_cycle γ.control u)

theorem links (q : Row Unit) :
    Controlled h.gate τ q ∅ (Diagram.labels (τ.frame q) ∅)
      ((Diagram.records (τ.path q.1)).link q.2) := by
  obtain ⟨γ,a,b,c,d,u,v⟩ := h.live q ∅
  exact h.result a b c d (Diagram.controlled_link γ.control u v)

end Prepared
end Light

end HaefligerThurston.Fourier.Tower
