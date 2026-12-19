import HopfEstimates

/-!
# A finite evaluation test and the fixed five-rule book

All alphabets, list lengths, tested discrepancies and product budgets
are chosen before the raw group or any actual variables are given.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Rewrite.Plan
open Summation
open scoped Classical commutatorElement
variable {G X Y : Type} [Group G] (P : Plan X Y)

def batch : Word (F X Y) := P.collected (formal X Y) ++ P.call (formal X Y) .unit

def lists : List (Word (F X Y)) :=
  [P.startRule.before,P.startRule.after,P.carryRule.before,P.carryRule.after,
    P.stopRule.before,P.stopRule.after,P.batch]

structure Tests where
  vars : Finset (Symbol X Y)
  K : ℕ
  pos : 1 ≤ K
  errors : List (F X Y)
  conjugators : List (F X Y)
  marked : Marked P.Source errors conjugators P.batch
  cover : ∀ u ∈ P.lists, Supported vars K u
  paid : ∀ w ∈ errors ++ conjugators, Supports vars K w

theorem has_tests : Nonempty P.Tests := by
  obtain ⟨e,c,h⟩ := marks ((P.mixed_collected _ P.source_tags).append
    (P.mixed_call _ P.source_tags .unit))
  obtain ⟨s,k,hk⟩ := finite_list (e ++ c)
  obtain ⟨t,n,hn⟩ := finite_row P.lists.flatten
  refine ⟨⟨s∪t,1+k+n,by omega,e,c,h,?_,?_⟩⟩
  · intro u hu
    have hw : Supported t n u := fun p hp => hn _ (List.mem_flatten.mpr ⟨u,hu,hp⟩)
    exact hw.mono Finset.subset_union_right (by omega)
  · intro w hw
    exact Supports.mono (hk w hw) Finset.subset_union_left (by omega)

def tests : P.Tests := Classical.choice P.has_tests

variable {P}

namespace Tests
variable (T : P.Tests) (J : ℕ)

def book : Book where
  w := P.u.length
  d := P.cost
  K := T.K
  J := J
  start := finiteRule P.startRule T.vars
  carry := finiteRule P.carryRule T.vars
  stop := finiteRule P.stopRule T.vars
  right := Eliminate.right J
  left := Eliminate.left J

lemma finite : (T.book J).FiniteVars := by
  intro r hr
  simp only [Book.rules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact limited P.startRule T.vars
  · exact limited P.carryRule T.vars
  · exact limited P.stopRule T.vars
  · exact inferInstanceAs (Finite (Eliminate.Alphabet J))
  · exact inferInstanceAs (Finite (Eliminate.Alphabet J))

lemma widths :
    (T.book J).start.width = P.cost + P.u.length ∧
    (T.book J).carry.width = 2 + 8*P.cost + P.u.length ∧
    (T.book J).stop.width = P.cost :=
  ⟨(width_finite _ _).trans P.start_width,(width_finite _ _).trans P.carry_width,
    (width_finite _ _).trans P.stop_width⟩

structure Check (base tiny : G → Prop) (d : Data X Y G) : Prop where
  aux : ∀ u ∈ T.vars, base (d.assign u)
  small : ∀ e ∈ T.errors, tiny (FreeGroup.lift d.assign e)

variable {J} {T} {A Next base tiny small factor : G → Prop} {d : Data X Y G}

lemma checked (h : T.Check base tiny d) (b : Estimates J T.K A Next base tiny small factor) :
    ∀ p ∈ P.output d ++ P.unitOutput d, Mark base small T.K p := by
  have c := (T.cover P.batch (by repeat' first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem _)).bound h.aux
  have e := T.marked.small (fun w hw => T.paid w (List.mem_append_right _ hw))
    h.aux h.small b.action
  rw [batch,on_append] at c e
  intro p hp
  exact ⟨(c _ hp).1,(c _ hp).2,e _ hp⟩

lemma start_step (h : T.Check base tiny d) (b : Estimates J T.K A Next base tiny small factor) :
    Uses (T.book J).start A [] (rev (P.unitOutput d) ++ P.single d .unit) := by
  exact use_finite (r:=P.startRule) (S:=T.vars)
    (T.cover _ (by exact List.mem_cons_self ..)) (T.cover _ (by repeat' first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem _))
    d.assign (b.legal T.pos _ b.one) (fun _ hx => b.legal T.pos _ (h.aux _ hx))
    rfl (P.start_new d)

lemma carry_step (h : T.Check base tiny d) (b : Estimates J T.K A Next base tiny small factor) :
    Uses (T.book J).carry A (P.single d .start ++ [(d.x,d.y)])
      (P.output d ++ P.single d .finish) := by
  exact use_finite (r:=P.carryRule) (S:=T.vars)
    (T.cover _ (by repeat' first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem _)) (T.cover _ (by repeat' first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem _))
    d.assign (b.legal T.pos _ b.one) (fun _ hx => b.legal T.pos _ (h.aux _ hx))
    (P.carry_old d) (P.carry_new d)

lemma stop_step (h : T.Check base tiny d) (b : Estimates J T.K A Next base tiny small factor) :
    Uses (T.book J).stop A (P.single d .unit) (P.unitOutput d) := by
  exact use_finite (r:=P.stopRule) (S:=T.vars)
    (T.cover _ (by repeat' first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem _)) (T.cover _ (by repeat' first | exact List.mem_cons_self .. | apply List.mem_cons_of_mem _))
    d.assign (b.legal T.pos _ b.one) (fun _ hx => b.legal T.pos _ (h.aux _ hx))
    (P.eval_single d .unit) rfl

/-- All transitions are simultaneous identities in the one raw group G.
Only tested variables, tested errors, conjugation and factor bounds enter. -/
theorem run (b : Estimates J T.K A Next base tiny small factor)
    (a : G → X → G) (c : G → G → Y → G) (active : G → G → G → Prop)
    (unit : T.Check base tiny (sample a c 1 1 1))
    (pairs : ∀ p x y, active p x y → T.Check base tiny (sample a c p x y)) :
    Run (T.book J) A Next (Mark base small T.K) active (fun p => P.S (a p)) where
  width p := P.length_S _
  start := by
    let d₀ := sample a c 1 1 1
    refine ⟨rev (P.unitOutput d₀),?_,?_,start_step unit b⟩
    · rw [rev_length,P.unit_length]; rfl
    · intro e he
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
      have r := checked unit b q (List.mem_append_right _ (List.mem_reverse.mp hq))
      exact ⟨r.2.1,r.1,r.2.2.symm⟩
  carry := by
    intro p x y h
    let d := sample a c p x y
    refine ⟨P.output d,P.output_length _,?_,carry_step (pairs _ _ _ h) b⟩
    exact fun e he => checked (pairs _ _ _ h) b e (List.mem_append_left _ he)
  stop := by
    refine ⟨P.unitOutput (sample a c 1 1 1),P.unit_length _,?_,stop_step unit b⟩
    exact fun e he => checked unit b e (List.mem_append_right _ he)
  remove _ h := b.remove h

end Tests
end HaefligerThurston.Hopf.Rewrite.Plan
