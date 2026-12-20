import FiniteDirect.SumSplit
import FiniteDirect.SumRules

/-!
# From finitely many pointwise replacement types to a simultaneous move

Each type carries two ordinary finite lists and an equality in a free
group. Only the active rows must realize the substitution. We explicitly
set inactive variables to the identity and pad unequal lists with blanks.
-/

open scoped Classical commutatorElement
namespace FiniteOrderTools.Summation
noncomputable section
variable {G E F X : Type} [Group G] [Group E] [Group F]

structure Rule where
  Alphabet : Type
  before : Word (FreeGroup Alphabet)
  after : Word (FreeGroup Alphabet)
  law : val before = val after

def Rule.width (r : Rule) := max r.before.length r.after.length

/-- Evaluate the indicated pair of words, or return a blank beyond the end. -/
def instantiate (l : Word (FreeGroup X)) (z : X → F) (k : ℕ) : F × F :=
  (FreeGroup.lift z (entry l k).1, FreeGroup.lift z (entry l k).2)

def activeVars (p : Row → Prop) (z : X → Row → F) : X → Row → F :=
  fun x i => if p i then z x i else 1

lemma active_eval (p : Row → Prop) (z : X → Row → F) (i : Row) (t : FreeGroup X) :
    FreeGroup.lift (activeVars p z) t i =
      if p i then FreeGroup.lift (fun x => z x i) t else 1 := by
  by_cases e : p i
  · have h : (atRow i).comp (FreeGroup.lift (activeVars p z)) =
        FreeGroup.lift (fun x => z x i) := by
      apply FreeGroup.ext_hom
      intro x
      simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
      change activeVars p z x i = z x i
      simp [activeVars,e]
    rw [ite_eq_left e]
    exact DFunLike.congr_fun h t
  · have h : (atRow i).comp (FreeGroup.lift (activeVars p z)) =
        (1 : FreeGroup X →* F) := by
      apply FreeGroup.ext_hom
      intro x
      simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
      change activeVars p z x i = 1
      simp [activeVars,e]
    rw [ite_eq_right e]
    exact DFunLike.congr_fun h t

def Table.pair (w : Table F) (i : Row) (j : ℕ) := (w.a i j,w.b i j)

/-- Restrict a pointwise equality to active rows, with the same
substitution for all slots in each such row. -/
lemma active_matches {p : Row → Prop} {w : Table F} {s : Start} {d : ℕ}
    {z : X → Row → F} {l : Word (FreeGroup X)}
    (h : ∀ i, p i → ∀ k < d, w.pair i (s i+k) = instantiate l (fun x => z x i) k) :
    Matches (w.select p) s d (entry l) (activeVars p z) := by
  constructor
  · intro k hk i
    rw [active_eval]
    by_cases e : p i
    · simpa [Table.select,mask,rows,e,Table.pair,instantiate]
        using congrArg Prod.fst (h i e k hk)
    · simp [Table.select,mask,rows,e]
  · intro k hk i
    rw [active_eval]
    by_cases e : p i
    · simpa [Table.select,mask,rows,e,Table.pair,instantiate]
        using congrArg Prod.snd (h i e k hk)
    · simp [Table.select,mask,rows,e]

lemma active_outside {p : Row → Prop} {w v : Table F} {m : Cut}
    (h : ∀ i, p i → ∀ j, ¬m i j → w.pair i j = v.pair i j) :
    SameOff m (w.select p).a (v.select p).a ∧ SameOff m (w.select p).b (v.select p).b := by
  constructor
  · intro i j hj
    by_cases e : p i
    · simpa [Table.select,mask,rows,e,Table.pair] using congrArg Prod.fst (h i e j hj)
    · simp [Table.select,mask,rows,e]
  · intro i j hj
    by_cases e : p i
    · simpa [Table.select,mask,rows,e,Table.pair] using congrArg Prod.snd (h i e j hj)
    · simp [Table.select,mask,rows,e]

namespace Packing
variable {C : Central E G} (B : Packing C F) {w v : Table F}

/-- Each input is a local substitution in the raw group F. -/
structure ByRule (w v : Table F) (p : Row → Prop) where
  rule : Rule
  s : Start
  z : rule.Alphabet → Row → F
  ready : B.Ready s (activeVars p z)
  old : ∀ i, p i → ∀ k < rule.width, w.pair i (s i+k) =
    instantiate rule.before (fun x => z x i) k
  new : ∀ i, p i → ∀ k < rule.width, v.pair i (s i+k) =
    instantiate rule.after (fun x => z x i) k
  outside : ∀ i, p i → ∀ j, ¬ Band s rule.width i j → w.pair i j = v.pair i j

def ByRule.move {B : Packing C F} {p : Row → Prop} (h : B.ByRule w v p) :
    B.Move (w.select p) (v.select p) where
  Alphabet := h.rule.Alphabet
  s := h.s
  d := h.rule.width
  before := entry h.rule.before
  after := entry h.rule.after
  z := activeVars p h.z
  ready := h.ready
  old := active_matches h.old
  new := active_matches h.new
  law := pad_law _ _ _ (le_max_left _ _) (le_max_right _ _) h.rule.law
  outsideA := (active_outside h.outside).1
  outsideB := (active_outside h.outside).2

def programOfRules (n : ℕ) (key : Row → ℕ) (bound : ∀ i, key i < n)
    (rules : ∀ k < n, B.ByRule w v (fun i => key i = k)) : B.Program w v :=
  ⟨n,key,bound,fun k hk => (rules k hk).move⟩

theorem cancel_by_rules (hp : Perfect G) (hw : B.Good w)
    (n : ℕ) (key : Row → ℕ) (bound : ∀ i, key i < n)
    (rules : ∀ k < n, B.ByRule w w.next (fun i => key i = k)) :
    B.Z (w.select (fun i => i.2 = 0)) = 1 :=
  B.two_shifts hp hw (B.programOfRules n key bound rules)

end Packing
end
end FiniteOrderTools.Summation
