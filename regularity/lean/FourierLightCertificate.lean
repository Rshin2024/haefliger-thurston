import FourierLightNormalize
import ChainCertificate
/-!
# One adjacent certificate and an actual gate on each selected trace
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
open Localize
variable {τ : Trace Q Unit} {R : Gauge.Rates} {b : ℕ}

def Prepared.certificate (h : Prepared τ R Q.d b) : Certificate τ () h.gate := by
  choose c depth sym level rates ok after using fun n S => h.live ((),n) S
  exact ⟨c,depth,sym,level,rates,ok,after⟩

lemma as_one (τ : Trace Q J) (j : J) {n : ℕ} {g : Lifts ι} (v : τ.Born (j,n) g) :
    (one τ j).Born ((),n) g := by
  obtain ⟨l,k,f⟩ := v
  exact ⟨l,⟨k.limit,fun x hx => k.source x hx⟩,f⟩

lemma agree (τ : Trace Q J) (j : J) {n : ℕ} {L : Set (Space ι)}
    {C : Wall.Tuples.Cluster (Actual ι)} (a : Diagram.Accept (one τ j) ((),n) L C) :
    Diagram.Accept τ (j,n) L C := by
  intro W w v
  apply a W _ v
  intro p hp q hq
  have h := w _ hp _ hq
  exact ⟨h.projects,as_one τ j h.left,as_one τ j h.right,h.close⟩

def certificate (τ : Trace Q J) (j : J) (h : Prepared (one τ j) R Q.d b) :
    Certificate τ j h.gate :=
  ⟨h.certificate.chart,h.certificate.depth,h.certificate.sym,h.certificate.level,
   h.certificate.rates,fun _ _ => agree τ j (h.certificate.ok _ _),
   fun _ _ => agree τ j (h.certificate.after _ _)⟩

open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {z : ℕ→Normal (Actual ι)} {l : ℕ→ℕ} {m : ℕ}

def at_entry (e : Seed.Result v l z m) (j : ℕ)
    (h : Prepared (e.input.entry j).trace R v.plan.d b) :
    Certificate e.input.trace j h.gate :=
  certificate e.input.trace j h

end Light

end HaefligerThurston.Fourier.Tower
