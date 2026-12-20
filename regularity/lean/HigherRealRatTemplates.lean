import HigherRealRatIntegral

/-!
# Unconditional all-degree integral templates on jet bands

The input exponent and stage cutoffs are chosen before the requested
precision. The finite signed lists then work simultaneously on all
arities and all tuples in the normalized argument group.
-/

noncomputable section
namespace HaefligerThurston
open IntegralBar

namespace IntegralBar.Tower
variable {D : Tower} {q n j : ℕ}

structure Filled (D : Tower) (q : ℕ) where
  lists : ∀ n, ListOf (D.G n n) (n+1)
  empty : lists 0 = []
  equations : ∀ n < q, D.Equation (fun i => sum (lists i)) n

lemma filled (D : Tower) (q : ℕ) (h : ∀ n < q, Kills (D.step n (n+1)) (n+1)) :
    Nonempty (D.Filled q) := by
  obtain ⟨v,h₀,hv⟩ := D.templates q h
  choose b hb using fun n => sum_surjective (v n)
  let a : ∀ n, ListOf (D.G n n) (n+1)
    | 0 => []
    | n+1 => b (n+1)
  have he : (fun n => sum (a n)) = v := by
    funext n
    cases n with
    | zero => exact h₀.symm
    | succ n => exact hb _
  exact ⟨⟨a,rfl,by rw [he];exact hv⟩⟩

namespace Filled
variable (P : D.Filled q)

def chains : D.Sequence := fun n => sum (P.lists n)

theorem expand (hn : n < q) (w : ListOf (D.X j) (n+1)) :
    d (sum (D.expand (P.lists (n+1)) w)) = push (D.input (n+1) j) (sum w) -
      push (D.step n j) (D.applyAt (P.chains n) j (d (sum w))) := by
  rw [D.expand_eq]
  exact D.evaluated (P.equations n hn) j (sum w)

theorem count (w : ListOf (D.X j) n) :
    (D.expand (P.lists n) w).length = w.length * (P.lists n).length :=
  D.expand_length _ _

theorem faces (hn : n < q) :
    d (P.chains (n+1)) =
      gen ℤ (D.input (n+1) (n+1) ∘ D.raw (n+1)) -
        (push ((D.step n (n+1)).comp (D.send n (fun i : Fin n => D.raw (n+1) i.succ))) (P.chains n) +
          ∑ a : Fin (n+1), (-1:ℤ)^(a.val+1) •
            push ((D.step n (n+1)).comp (D.send n
              (Fin.contractNth a (·*·) (D.raw (n+1))))) (P.chains n)) :=
  D.faces (P.equations n hn)

end Filled
end IntegralBar.Tower

namespace Evaluation.Slots.Arity.Precision
open Hopf WeightedCE.Grading
variable {P : Precision} {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

lemma Level.nil (L : P.Level) (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) :
    LieRing.IsNilpotent (L.Lie ι j) :=
  Slice.nilpotent _ (by have := L.positive;omega)

lemma Level.Later.kills {L M : P.Level} (h : L.Later M) {j k : ℕ}
    (hk : WeightedCE.Kills (h.lieStep ι j) k) : IntegralBar.Kills (h.step ι j) k := by
  have := L.nil ι j
  have := M.nil ι j
  exact RationalCE.integral_kills (L.stage ι j) (M.stage ι j) (Dynkin.normalized _) hk

namespace Ladder
variable {S : Ladder P}

theorem direct (h : S.CEZero ι q) (i : ℕ) (hi : i < q) :
    Hopf.induced ((S.next i).step ι (i+1)) (i+1) = 0 :=
  kills_zero _ ((S.next i).kills (h i hi))

theorem direct_templates (h : S.CEZero ι q) : Nonempty ((S.tower ι).Filled q) :=
  (S.tower ι).filled q (fun n hn => (S.next n).kills (h n hn))

end Ladder
end Evaluation.Slots.Arity.Precision

namespace Width
open Evaluation.Slots.Arity.Precision
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

theorem Schedule.direct_zero (S : Schedule ι q) {N : ℕ} (hN : S.d 0 < N)
    (hq : q ≤ Fintype.card ι) (i : ℕ) (hi : i < q) :
    Hopf.induced (((S.ladder N).next i).step ι (i+1)) (i+1) = 0 :=
  Ladder.direct (S.ce_zero hN hq) i hi

theorem Schedule.direct_templates (S : Schedule ι q) {N : ℕ} (hN : S.d 0 < N)
    (hq : q ≤ Fintype.card ι) : Nonempty (((S.ladder N).tower ι).Filled q) :=
  Ladder.direct_templates (S.ce_zero hN hq)

theorem universal_integral_templates (ι : Type) [Fintype ι] [DecidableEq ι]
    (q : ℕ) (hq : q ≤ Fintype.card ι) :
    ∃ S : Schedule ι q, ∀ N : ℕ, S.d 0 < N →
      Nonempty (((S.ladder N).tower ι).Filled q) := by
  obtain ⟨S⟩ := universal_stages ι q
  exact ⟨S,fun _ hN => Schedule.direct_templates S hN hq⟩

end Width
end HaefligerThurston
