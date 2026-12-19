import HopfBlocks
import HopfTemplates
import EvaluationPlan

/-!
# The five local replacements for the genuine universal jet input

There are two entry points. The sparse BCH polynomial gives the
unconditional formal template below. The template used for actual
evaluation also carries the same five-rule construction.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Rewrite
open Summation
variable {X Y : Type}

/-- Quantifier order for a complete family of finite block replacements.
The test sets, budget and rule alphabets are independent of the group
and all actual input maps. -/
def Compiled (P : Plan X Y) : Prop :=
  ∀ J : ℕ, ∃ (B : Book) (I : Finset X) (K : Finset Y),
    B.FiniteVars ∧ B.w = P.u.length ∧ B.d = 6*P.u.length + P.v.length ∧ B.J = J ∧
    (∀ {G : Type} [Group G] {A Next base tiny small factor : G → Prop}
      {ready : G → G → Prop} {a : G → X → G} {b : G → G → Y → G},
      Estimates J B.K A Next base tiny small factor →
      (∀ x, Next x → A x) → ready 1 1 →
      (∀ x y, ready x y → P.PairTags I K base tiny a b x y) →
      Rows.Allowed B A Next (Mark base small B.K) (calls ready) (fun p => P.S (a p)))

theorem Plan.compiled (P : Plan X Y) : Compiled P := by
  intro J
  exact ⟨P.tests.book J,P.tests.inputs,P.tests.pairs,P.tests.finite J,rfl,rfl,rfl,
    fun e h i k => P.tests.allowed e h i k⟩

open Evaluation Evaluation.Slots
attribute [local instance] Evaluation.Slots.coeffRing
variable (ι : Type) [Fintype ι] [DecidableEq ι] {s₀ s t : ℝ} {N : ℕ}

/-- The formal plan retains the actual two substitution maps and
the merge, and all right arguments evaluate to the identity. -/
theorem integral_rules [Nontrivial ι] (hs : 0 < s₀) (h : s₀ < s) (k : s < t) (hN : 4 < N) :
    ∃ P : Plan (Single ι s N) (Pair ι t N),
      P.l = name ι (hs.le.trans h.le) k N (raw ι (0:Fin 2)) ∧
      P.r = name ι (hs.le.trans h.le) k N (raw ι (1:Fin 2)) ∧
      P.m = name ι (hs.le.trans h.le) k N (inner ι hs (Dynkin.bounded (N+1))) ∧
      Exp.eval (assoc ι (a:=2) (by decide) (Dynkin.bounded_certificate (N+1))) (freeVal P.u)
        = Hopf.Input.atOne ι hs h hN ∧
      (∀ e ∈ P.v, Exp.eval (assoc ι (a:=1) le_rfl
        ((Dynkin.bounded_certificate (N+1)).down (Nat.le_succ N))) e.2 = 0) ∧
      Compiled P := by
  obtain ⟨u,v,hu,hv,he⟩ := integral_templates ι hs h k hN
  let P : Plan (Single ι s N) (Pair ι t N) :=
    ⟨u,v,_,_,_,hv⟩
  exact ⟨P,rfl,rfl,rfl,hu,he,P.compiled⟩

theorem evaluated_rules [Nontrivial ι] (hs : 0 < s₀) (h : s₀ < s) (k : s < t)
    (he : t ≤ 1) (hN : 4 < N) :
    ∃ T : Template ι hs h k hN, Compiled T.plan ∧
      Sound T (existence ι) he (firstArg ι) (nextArg ι) (pair_inside ι false) ∧
      (∀ w : List (Part ι s t N), Regular t (w.map (render k he)).prod) ∧
      (∀ (I : Type) [Fintype I] (q : I → T.Row), T.Bounds he q) := by
  obtain ⟨T,u,v,w⟩ := evaluated_words ι hs h k he hN
  exact ⟨T,T.plan.compiled,u,v,w⟩

end HaefligerThurston.Hopf.Rewrite
