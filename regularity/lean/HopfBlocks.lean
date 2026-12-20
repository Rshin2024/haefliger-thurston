import HopfSample
import RowsCarry

/-!
# The exact local hypothesis for the grid assembly

One finite pair of test sets suffices for all seven calls. For each
admissible tuple the assumptions refer only to individual auxiliary
letters, the recovery error, the three face errors, and the prescribed
relators. The algebra produces the five fixed rules required by Rows.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Rewrite
open Summation
open scoped commutatorElement

variable {G X Y : Type} [Group G]

def calls (ready : G → G → Prop) (p x y : G) : Prop :=
  ∀ j : Job, ready (args p x y j.slots.1) (args p x y j.slots.2.1)

namespace Plan
variable (P : Plan X Y)

/-- Estimates on one binary input. Recovery is needed only for the
first argument because both original letters occur as first arguments. -/
structure PairTags (I : Finset X) (J : Finset Y) (base tiny : G → Prop)
    (a : G → X → G) (b : G → G → Y → G) (x y : G) : Prop where
  original : base x
  unary₁ : ∀ i ∈ I, base (a x i)
  unary₂ : ∀ i ∈ I, base (a y i)
  product : ∀ i ∈ I, base (a (x*y) i)
  binary : ∀ j ∈ J, base (b x y j)
  recovery : tiny ((val (P.S (a x)))⁻¹ * x)
  left : ∀ i ∈ I, tiny ((b x y (P.l i))⁻¹ * a x i)
  right : ∀ i ∈ I, tiny ((b x y (P.r i))⁻¹ * a y i)
  merge : ∀ i ∈ I, tiny ((b x y (P.m i))⁻¹ * a (x*y) i)
  rel : ∀ e ∈ P.v, tiny (FreeGroup.lift (b x y) e.2)

variable {P} {I : Finset X} {J : Finset Y}
  {A Next base tiny small factor : G → Prop} {ready : G → G → Prop}
  {a : G → X → G} {b : G → G → Y → G} {p x y : G}

lemma sample_of_pairs
    (h : ∀ x y, ready x y → P.PairTags I J base tiny a b x y)
    (e : calls ready p x y) : P.Sample I J base tiny (sample a b p x y) := by
  have hj (j : Job) := h _ _ (e j)
  have hm (j : Job) : ∀ i ∈ I, base (a (args p x y j.slots.2.2) i) := by
    rw [← slots_mul]
    exact (hj j).product
  refine ⟨⟨(hj .ix).recovery,(hj .iy).recovery,fun j => (hj j).left,fun j => (hj j).right,
    ?_,fun j => (hj j).rel⟩,⟨(hj .ix).original,(hj .iy).original⟩,?_,fun j => (hj j).binary⟩
  · intro j
    have u := (hj j).merge
    rw [slots_mul] at u
    exact u
  · intro i
    cases i with
    | unit => exact (hj .unit).unary₁
    | x => exact (hj .ix).unary₁
    | y => exact (hj .iy).unary₁
    | ix => exact (hj .ix).unary₂
    | iy => exact (hj .iy).unary₂
    | start => exact (hj .first).unary₁
    | px => exact hm .first
    | pxy => exact hm .second
    | pxyi => exact hm .third
    | finish => exact hm .fourth

namespace Tests
variable (T : P.Tests) {n : ℕ}

/-- A pending prefix is also controlled by the same finite tests. -/
lemma unit_inside {d : Data X Y G} (h : P.Sample T.inputs T.pairs base tiny d)
    (b : Estimates n T.K A Next base tiny small factor) :
    RowIn A (P.single d .unit) := by
  have s : Supported T.vars T.K (P.single (formal X Y) .unit) :=
    T.cover P.stopRule.before (by repeat' first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem _)
  have c := s.bound (T.sample_check h).aux
  rw [P.eval_single] at c
  exact c.weaken b.aux

lemma finish_inside {d : Data X Y G} (h : P.Sample T.inputs T.pairs base tiny d)
    (b : Estimates n T.K A Next base tiny small factor) :
    RowIn A (P.single d .finish) := by
  have s : Supported T.vars T.K (P.collected (formal X Y) ++ P.single (formal X Y) .finish) :=
    T.cover P.carryRule.after (by repeat' first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem _)
  have c : Supported T.vars T.K (P.single (formal X Y) .finish) :=
    fun q hq => s q (List.mem_append_right _ hq)
  have k := c.bound (T.sample_check h).aux
  rw [P.eval_single] at k
  exact k.weaken b.aux

/-- Bridge to the actual row-route interface. All predicates are in G.
No free equality, choice of rule, or statement about lifts is an input. -/
theorem allowed (e : Estimates n T.K A Next base tiny small factor)
    (weaken : ∀ x, Next x → A x)
    (unit : ready 1 1)
    (h : ∀ x y, ready x y → P.PairTags T.inputs T.pairs base tiny a b x y) :
    Rows.Allowed (T.book n) A Next (Mark base small T.K) (calls ready) (fun p => P.S (a p)) := by
  have h₀ : calls ready 1 1 1 := by
    intro j
    cases j <;> simpa [args,Job.slots] using unit
  have h₁ := sample_of_pairs h h₀
  refine ⟨T.run_samples e a b _ h₁ (fun _ _ _ he => sample_of_pairs h he),
    e.legal T.pos _ e.one, fun _ hm => ⟨e.aux _ hm.1,e.aux _ hm.2.1⟩,
    weaken,T.unit_inside h₁ e,?_⟩
  intro p x y he
  exact T.finish_inside (sample_of_pairs h he) e

end Tests
end Plan
end HaefligerThurston.Hopf.Rewrite
