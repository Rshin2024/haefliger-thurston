import HigherRealBarInput

/-! Actual stage groups and all their normalized substitution maps form
the tower required by the integral induction. The rational comparison
and the absence of integral torsion are recorded separately. -/

noncomputable section
namespace HaefligerThurston.Evaluation.Slots.Arity.Precision
open Polynomial Hopf IntegralBar
attribute [local instance] Slots.coeffRing

structure Ladder (P : Precision) where
  level : ℕ → P.Level
  next : ∀ i, (level i).Later (level (i+1))

namespace Ladder
variable {P : Precision} (S : Ladder P) (ι : Type) [Fintype ι] [DecidableEq ι]

def tower : Tower where
  X := P.Arg ι
  G i := (S.level i).G ι
  raw j := P.tuple j ι
  input i := (S.level i).input ι
  step i := (S.next i).step ι
  replace := Precision.replace
  send i := (S.level i).send
  generators := replace_tuple
  input_natural i := (S.level i).input_natural
  compose i := (S.level i).compose
  input_step i := (S.next i).input_step ι
  send_step i := (S.next i).natural

/-- At each transition, only a natural rational comparison square
and torsion-freeness in the target degree are requested. The chain
conclusion and the CE hypotheses are separate statements. -/
structure Bridge (q : ℕ) : Prop where
  rational : ∀ i < q, Nonempty (Hopf.Comparison ((S.next i).lieStep ι (i+1))
      ((S.next i).step ι (i+1)) (i+1))
  primitive : ∀ i < q, Primitive ((S.level (i+1)).G ι (i+1)) (i+1)

def CEZero (q : ℕ) : Prop :=
  ∀ i < q, WeightedCE.Kills ((S.next i).lieStep ι (i+1)) (i+1)

variable {ι S} {q : ℕ}

theorem integral (B : S.Bridge ι q) (h : S.CEZero ι q) (i : ℕ) (hi : i<q) :
    Hopf.induced ((S.next i).step ι (i+1)) (i+1) = 0 :=
  integral_zero (B.rational i hi).some (B.primitive i hi) (h i hi)

theorem formulas (B : S.Bridge ι q) (h : S.CEZero ι q) :
    ∃ T : (S.tower ι).Sequence, T 0 = 0 ∧ (∀ n < q, (S.tower ι).Equation T n) ∧
      ∀ n < q, ∀ j, ∀ z : Chains ℤ (P.Arg ι j) (n+1),
        IntegralBar.d ((S.tower ι).applyAt (T (n+1)) j z) =
          IntegralBar.push ((S.level (n+1)).input ι j) z -
          IntegralBar.push ((S.next n).step ι j) ((S.tower ι).applyAt (T n) j (IntegralBar.d z)) := by
  apply (S.tower ι).templates_on_all_tuples
  intro n hn
  exact IntegralBar.compare (B.rational n hn).some (B.primitive n hn) (h n hn)

end Ladder
end HaefligerThurston.Evaluation.Slots.Arity.Precision
