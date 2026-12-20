import EvaluationProducts
/-!
# A common alphabet for all the estimates on the two-input identity

The cost parameters can be chosen simultaneously for any fixed finite
selection of letters, relators, recovery tests and arbitrary products,
including products mixing the four evaluated alphabets.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Slots
open Hopf Summation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {s₀ s t : ℝ}
  {hs : 0 < s₀} {h : s₀ < s} {k : s < t} {hN : 4 < N}

abbrev firstArg (ι : Type) [Fintype ι] [DecidableEq ι] := pairField ι false
abbrev nextArg (ι : Type) [Fintype ι] [DecidableEq ι] := pairField ι true
abbrev productArg (ι : Type) [Fintype ι] [DecidableEq ι] :=
  product (firstArg ι) (nextArg ι) (pair_inside ι false)

inductive Part (ι : Type) [Fintype ι] [DecidableEq ι] (s t : ℝ) (N : ℕ) where
  | first (u : FreeGroup (Single ι s N))
  | next (u : FreeGroup (Single ι s N))
  | product (u : FreeGroup (Single ι s N))
  | pair (u : FreeGroup (Pair ι t N))

def render (k : s < t) (he : t ≤ 1) : Part ι s t N → Transform ι (Two ι)
  | .first u => (letter (k.le.trans he) N (firstArg ι)).word (existence ι) u
  | .next u => (letter (k.le.trans he) N (nextArg ι)).word (existence ι) u
  | .product u => (letter (k.le.trans he) N (productArg ι)).word (existence ι) u
  | .pair u => (pair he N (firstArg ι) (nextArg ι)).word (existence ι) u

namespace Template
variable (T : Template ι hs h k hN) (he : t ≤ 1)

inductive Row (T : Template ι hs h k hN) where
  | high (w : List (Part ι s t N))
  | recoverFirst
  | recoverNext
  | recoverProduct
  | relator (u : FreeGroup (Pair ι t N)) (mem : ∃ v, (v,u) ∈ T.v)
  | matchFirst (x : Single ι s N)
  | matchNext (x : Single ι s N)
  | matchProduct (x : Single ι s N)

abbrev rowType (ι : Type) [Fintype ι] := ℕ × Maps ι (Two ι) × Maps ι (Two ι)

def comparison : T.Row → rowType ι
  | .high w => (1,actual (w.map (render k he)).prod,fixed ι (Two ι))
  | .recoverFirst => (N+1, actual (render k he (.first (freeVal T.u))), points (translate 4 (firstArg ι)))
  | .recoverNext => (N+1, actual (render k he (.next (freeVal T.u))), points (translate 4 (nextArg ι)))
  | .recoverProduct => (N+1, actual (render k he (.product (freeVal T.u))), points (translate 4 (productArg ι)))
  | .relator u _ => (N,actual (render k he (.pair u)),fixed ι (Two ι))
  | .matchFirst x =>
    (N,actual (render k he (.pair (FreeGroup.of (left ι (hs.le.trans h.le) k N x)))),
      actual (render k he (.first (FreeGroup.of x))))
  | .matchNext x =>
    (N,actual (render k he (.pair (FreeGroup.of (right ι (hs.le.trans h.le) k N x)))),
      actual (render k he (.next (FreeGroup.of x))))
  | .matchProduct x =>
    (N,actual (render k he (.pair (FreeGroup.of (merged ι hs h k N x)))),
      actual (render k he (.product (FreeGroup.of x))))

lemma verified : Sound T (existence ι) he (firstArg ι) (nextArg ι) (pair_inside ι false) :=
  T.sound _ _ _ _ _ (pair_inside ι true)

include T h hs hN in
lemma part_good (w : Part ι s t N) : Good t 1 (render k he w) := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := T.verified he
  cases w with
  | first u => exact ⟨(h₁.1 u).1.enlarge k.le,(h₁.1 u).2.agree⟩
  | next u => exact ⟨(h₂.1 u).1.enlarge k.le,(h₂.1 u).2.agree⟩
  | product u => exact ⟨(h₃.1 u).1.enlarge k.le,(h₃.1 u).2.agree⟩
  | pair u => exact ⟨(h₄.1 u).1,(h₄.1 u).2.agree⟩

theorem rows (r : T.Row) :
    Error (T.comparison he r).1 (T.comparison he r).2.1 (T.comparison he r).2.2 := by
  obtain ⟨h₁,h₂,h₃,h₄,_,h₅,h₆,h₇⟩ := T.verified he
  cases r with
  | high w => exact (Good.prod he (render k he) (T.part_good he) w).error he
  | recoverFirst => exact h₁.2
  | recoverNext => exact h₂.2
  | recoverProduct => exact h₃.2
  | relator u mem =>
    obtain ⟨v,hv⟩ := mem
    exact h₄.2 (v,u) hv
  | matchFirst x =>
    simp only [comparison,render,Alphabet.word,FreeGroup.lift_apply_of]
    exact h₅ x
  | matchNext x =>
    simp only [comparison,render,Alphabet.word,FreeGroup.lift_apply_of]
    exact h₆ x
  | matchProduct x =>
    simp only [comparison,render,Alphabet.word,FreeGroup.lift_apply_of]
    exact h₇ x

end Template
end HaefligerThurston.Evaluation.Slots
