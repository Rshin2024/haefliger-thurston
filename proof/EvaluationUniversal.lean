import EvaluationNumerics
import HopfBCH
/-!
# One fixed integral template at arbitrary precision

The coefficient variables are honest jets over the width algebra.
The entire group-law and homology argument in this file is unconditional.
No analytic theorem is used to obtain the finite words.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Slots
open Hopf Summation
attribute [local instance] coeffRing
variable (ι : Type) [Fintype ι] [DecidableEq ι] {N : ℕ} {s₀ s t : ℝ}

def terms (N : ℕ) := Dynkin.polynomial (N+2)
lemma bch2 (N : ℕ) : BCH (N+2) (terms N) := Dynkin.certificate _
lemma bch1 (N : ℕ) : BCH (N+1) (terms N) := (bch2 N).down (by omega)
lemma bch (N : ℕ) : BCH N (terms N) := (bch2 N).down (by omega)

def left (hs : 0 ≤ s) (k : s < t) (N : ℕ) := name ι hs k N (raw ι (0:Fin 2))
def right (hs : 0 ≤ s) (k : s < t) (N : ℕ) := name ι hs k N (raw ι (1:Fin 2))
def merged (hs : 0 < s₀) (h : s₀ < s) (k : s < t) (N : ℕ) :=
  name ι (hs.le.trans h.le) k N (inner ι hs (terms N))

abbrev unaryLaw (ι : Type) [Fintype ι] [DecidableEq ι] (s : ℝ) (N : ℕ) :
    AssociativeOn (terms N) (Single ι s N) := assoc ι (by decide) (bch1 N)
abbrev binaryLaw (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℝ) (N : ℕ) :
    AssociativeOn (terms N) (Pair ι t N) := assoc ι (by decide) (bch N)

structure Template (hs : 0 < s₀) (h : s₀ < s) (k : s < t) (hN : 4 < N) where
  u : Word (Single ι s N)
  v : Word (FreeGroup (Pair ι t N))
  target : Exp.eval (unaryLaw ι s N) (freeVal u) = Input.atOne ι hs h hN
  equality : substituted (left ι (hs.le.trans h.le) k N) (right ι (hs.le.trans h.le) k N)
    (merged ι hs h k N) u = val v
  relators : ∀ e ∈ v, Exp.eval (binaryLaw ι t N) e.2 = 0

theorem exists_template [Nontrivial ι] (hs : 0 < s₀) (h : s₀ < s) (k : s < t) (hN : 4 < N) :
    Nonempty (Template ι hs h k hN) := by
  obtain ⟨u,v,hu,hv,hr⟩ := words ι hs h k hN (Dynkin.normalized (N+2)) (bch1 N)
  exact ⟨⟨u,v,hu,hv,hr⟩⟩

end HaefligerThurston.Evaluation.Slots
