import HopfCard
import EvaluationTemplates

/-!
# Integral templates for two formal inputs, with no comparison hypotheses

All support systems, substitution maps and stage groups are instantiated.
The free-word witnesses are finite lists over actual exponential coordinates.
The multiplication uses the explicit sparse finite BCH polynomial.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open Summation Evaluation Evaluation.Slots

variable (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  {s₀ s t : ℝ} {N : ℕ}

attribute [local instance] Evaluation.Slots.coeffRing

/-- For every cutoff and dimension at least two, the same finite lists
work before any specialization of the two jet variables. -/
theorem integral_templates (hs : 0 < s₀) (h : s₀ < s) (k : s < t) (hN : 4 < N) :
    ∃ (u : Word (Single ι s N)) (v : Word (FreeGroup (Pair ι t N))),
      Exp.eval (assoc ι (a:=2) (by decide) (Dynkin.bounded_certificate (N+1))) (freeVal u)
        = Input.atOne ι hs h hN ∧
      substituted (name ι (hs.le.trans h.le) k N (raw ι (0:Fin 2)))
        (name ι (hs.le.trans h.le) k N (raw ι (1:Fin 2)))
        (name ι (hs.le.trans h.le) k N (inner ι hs (Dynkin.bounded (N+1)))) u = val v ∧
      ∀ e ∈ v, Exp.eval (assoc ι (a:=1) le_rfl
        ((Dynkin.bounded_certificate (N+1)).down (Nat.le_succ N))) e.2 = 0 :=
  words ι hs h k hN (Dynkin.bounded_normalized (by omega : 2 < N+1))
    (Dynkin.bounded_certificate (N+1))

end HaefligerThurston.Hopf
