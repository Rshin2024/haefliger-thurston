import HopfTests

/-!
# Only finite sets of literal letter estimates are needed

A sample consists of the original pair, the unary families evaluated
at the ten places, and common binary letters for each of the seven
defect calls. The two input sets and all relator tests are fixed.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Rewrite.Plan
open Summation
open scoped Classical commutatorElement
variable {G X Y : Type} [Group G] {I : Finset X} {J : Finset Y}
    (P : Plan X Y)

structure Accurate (I : Finset X) (tiny : G → Prop) (d : Data X Y G) : Prop where
  first : tiny ((val (P.S (d.one .x)))⁻¹ * d.x)
  second : tiny ((val (P.S (d.one .y)))⁻¹ * d.y)
  left : ∀ (j : Job) i, i ∈ I → tiny ((d.two j (P.l i))⁻¹ * d.one j.slots.1 i)
  right : ∀ (j : Job) i, i ∈ I → tiny ((d.two j (P.r i))⁻¹ * d.one j.slots.2.1 i)
  merge : ∀ (j : Job) i, i ∈ I → tiny ((d.two j (P.m i))⁻¹ * d.one j.slots.2.2 i)
  rel : ∀ (j : Job) e, e ∈ P.v → tiny (FreeGroup.lift (d.two j) e.2)

structure Sample (I : Finset X) (J : Finset Y) (base tiny : G → Prop) (d : Data X Y G)
    : Prop extends P.Accurate I tiny d where
  original : base d.x ∧ base d.y
  unary : ∀ (i : Place) u, u ∈ I → base (d.one i u)
  binary : ∀ (j : Job) v, v ∈ J → base (d.two j v)

variable {P} {d : Data X Y G} {base tiny : G → Prop}

lemma Accurate.restrict {K : Finset X} (h : P.Accurate I tiny d) (e : K ⊆ I) :
    P.Accurate K tiny d :=
  ⟨h.first,h.second,fun j i hi => h.left j i (e hi),fun j i hi => h.right j i (e hi),
    fun j i hi => h.merge j i (e hi),h.rel⟩

lemma lift_rel (d : Data X Y G) (j : Job) (w : FreeGroup Y) :
    FreeGroup.lift d.assign (FreeGroup.lift ((formal X Y).two j) w) =
      FreeGroup.lift (d.two j) w := by
  have e : (FreeGroup.lift d.assign).comp (FreeGroup.lift ((formal X Y).two j)) =
      FreeGroup.lift (d.two j) := by
    apply FreeGroup.ext_hom
    intro i
    simp [formal,Data.assign]
  exact DFunLike.congr_fun e w

lemma eval_val_single (P : Plan X Y) (d : Data X Y G) (i : Place) :
    FreeGroup.lift d.assign (val (P.single (formal X Y) i)) = val (P.S (d.one i)) := by
  rw [← val_map,P.eval_single]
  rfl

def Covered (P : Plan X Y) (I : Finset X) (e : F X Y) :=
  ∀ {G : Type} [Group G] (tiny : G → Prop) (d : Data X Y G),
    P.Accurate I tiny d → tiny (FreeGroup.lift d.assign e)

lemma Covered.mono {K : Finset X} {w : F X Y}
    (h : P.Covered I w) (e : I ⊆ K) : P.Covered K w :=
  fun tiny d hz => h tiny d (hz.restrict e)

lemma covers_source {e : F X Y} (h : P.Source e) : ∃ I, P.Covered I e := by
  cases h with
  | x =>
    refine ⟨∅,?_⟩
    intro G _ tiny d h
    rw [map_mul,map_inv,P.eval_val_single]
    simpa [formal,Data.assign] using h.first
  | y =>
    refine ⟨∅,?_⟩
    intro G _ tiny d h
    rw [map_mul,map_inv,P.eval_val_single]
    simpa [formal,Data.assign] using h.second
  | left j i =>
    refine ⟨{i},?_⟩
    intro G _ tiny d h
    rw [map_mul,map_inv]
    simpa [formal,Data.assign] using h.left j i (Finset.mem_singleton_self _)
  | right j i =>
    refine ⟨{i},?_⟩
    intro G _ tiny d h
    rw [map_mul,map_inv]
    simpa [formal,Data.assign] using h.right j i (Finset.mem_singleton_self _)
  | merge j i =>
    refine ⟨{i},?_⟩
    intro G _ tiny d h
    rw [map_mul,map_inv]
    simpa [formal,Data.assign] using h.merge j i (Finset.mem_singleton_self _)
  | rel j e he =>
    refine ⟨∅,?_⟩
    intro G _ tiny d h
    rw [lift_rel]
    exact h.rel _ _ he

lemma covers_list {l : List (F X Y)} (h : ∀ e ∈ l, P.Source e) :
    ∃ I, ∀ e ∈ l, P.Covered I e := by
  induction l with
  | nil => exact ⟨∅,by simp⟩
  | cons e l ih =>
    obtain ⟨I,hi⟩ := covers_source (h e (List.mem_cons_self ..))
    obtain ⟨J,hj⟩ := ih (fun p hp => h _ (List.mem_cons_of_mem e hp))
    refine ⟨I∪J,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact Covered.mono hi Finset.subset_union_left
    · exact Covered.mono (hj _ hp) Finset.subset_union_right

def unaryLabels : Symbol X Y → Finset X
  | .unary _ i => {i}
  | _ => ∅

def binaryLabels : Symbol X Y → Finset Y
  | .binary _ i => {i}
  | _ => ∅

namespace Tests
variable (T : P.Tests)

def inputs : Finset X := (covers_list T.marked.1).choose ∪ T.vars.biUnion unaryLabels
def pairs : Finset Y := T.vars.biUnion binaryLabels

lemma sample_check (h : P.Sample T.inputs T.pairs base tiny d) :
    T.Check base tiny d := by
  constructor
  · intro v hv
    cases v with
    | x => exact h.original.1
    | y => exact h.original.2
    | unary q i =>
      exact h.unary q i (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨_,hv,Finset.mem_singleton_self _⟩))
    | binary j i =>
      exact h.binary j i (Finset.mem_biUnion.mpr ⟨_,hv,Finset.mem_singleton_self _⟩)
  · intro e he
    exact (covers_list T.marked.1).choose_spec e he tiny d
      (h.toAccurate.restrict Finset.subset_union_left)

theorem run_samples {A Next small factor : G → Prop} {n : ℕ}
    (b : Estimates n T.K A Next base tiny small factor)
    (a : G → X → G) (c : G → G → Y → G) (active : G → G → G → Prop)
    (unit : P.Sample T.inputs T.pairs base tiny (sample a c 1 1 1))
    (calls : ∀ p x y, active p x y → P.Sample T.inputs T.pairs base tiny (sample a c p x y)) :
    Run (T.book n) A Next (Mark base small T.K) active (fun p => P.S (a p)) :=
  run b a c active (T.sample_check unit) (fun _ _ _ h => T.sample_check (calls _ _ _ h))

end Tests
end HaefligerThurston.Hopf.Rewrite.Plan
