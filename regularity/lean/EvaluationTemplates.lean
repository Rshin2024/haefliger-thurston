import EvaluationFaithful
import EvaluationSlots
import Hopf
/-!
# A single universal BCH identity gives integral universal words

The actual bands, projection, two outer maps and the merge map are all
fixed. There are no comparison squares, associativity hypotheses, or
chosen substitution maps in this result.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Slots
open Hopf Summation
variable (ι : Type) [Fintype ι] [DecidableEq ι]
  {j a N : ℕ} {s t : ℝ} {ts : Terms}

theorem assoc (ha : 1 ≤ a) (hb : BCH N ts) : AssociativeOn ts (Jet ι j s a N) :=
  Poly.band_assoc (S ι j s) ha hb

abbrev Single (s : ℝ) (N : ℕ) := Jet ι 1 s 2 (N+1)
abbrev Pair (t : ℝ) (N : ℕ) := Jet ι 2 t 1 N

attribute [local instance] coeffRing

def name (hs : 0 ≤ s) (k : s < t) (N : ℕ) (V : ι → Polynomial (A ι 2)) :
    Single ι s N →ₗ⁅ℚ⁆ Pair ι t N :=
  (second ι hs k N).comp (morph s 2 (N+1) V)

variable [Nontrivial ι] {s₀ : ℝ}

theorem words (hs : 0 < s₀) (h : s₀ < s) (k : s < t) (hN : 4 < N)
    (ht : Normalized ts) (hb : BCH (N+1) ts) :
    ∃ (u : Word (Single ι s N)) (v : Word (FreeGroup (Pair ι t N))),
      Exp.eval (assoc ι (a:=2) (by decide) hb) (freeVal u) = Input.atOne ι hs h hN ∧
      substituted (name ι (hs.le.trans h.le) k N (raw ι (0:Fin 2)))
        (name ι (hs.le.trans h.le) k N (raw ι (1:Fin 2)))
        (name ι (hs.le.trans h.le) k N (inner ι hs ts)) u = val v ∧
      ∀ e ∈ v, Exp.eval (assoc ι (a:=1) le_rfl (hb.down (Nat.le_succ N))) e.2 = 0 :=
  associative_words ι hs h k hN ht
    (assoc ι (by decide) hb) (assoc ι (by decide) hb) (assoc ι (by decide) hb)
    (assoc ι le_rfl (hb.down (Nat.le_succ N)))
    (morph s 2 (N+1) (raw ι (0:Fin 2))) (morph s 2 (N+1) (raw ι (1:Fin 2)))
    (morph s 2 (N+1) (inner ι hs ts))
    (outer ι hs h hN 0) (outer ι hs h hN 1) (interior ι hs h hN ts)

end HaefligerThurston.Evaluation.Slots
