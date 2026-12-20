import HopfCollect

/-!
# Four literal free rules for the local calculation

Each rule has a fixed alphabet before evaluation. Only the indicated
finite words are used. The middle rule processes a pending prefix
and one original commutator. The endpoint rules introduce or remove
the pending list at the identity.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Rewrite
open Summation
open scoped commutatorElement

variable {G X Y : Type} [Group G]

inductive Symbol (X Y : Type)
  | x
  | y
  | unary (i : Place) (a : X)
  | binary (j : Job) (b : Y)

abbrev F (X Y : Type) := FreeGroup (Symbol X Y)

def formal (X Y : Type) : Data X Y (F X Y) where
  x := FreeGroup.of .x
  y := FreeGroup.of .y
  one i a := FreeGroup.of (.unary i a)
  two j b := FreeGroup.of (.binary j b)

def Data.assign (d : Data X Y G) : Symbol X Y → G
  | .x => d.x
  | .y => d.y
  | .unary i a => d.one i a
  | .binary j b => d.two j b

def sample (a : G → X → G) (b : G → G → Y → G) (p x y : G) : Data X Y G where
  x := x
  y := y
  one i := a (args p x y i)
  two j := b (args p x y j.slots.1) (args p x y j.slots.2.1)

namespace Plan
variable (P : Plan X Y)

/-- A symbolic list of all possible small sources. Only a finite
subset will be tested for the particular plan. -/
inductive Source : F X Y → Prop
  | x : Source ((val (P.single (formal X Y) .x))⁻¹ * (formal X Y).x)
  | y : Source ((val (P.single (formal X Y) .y))⁻¹ * (formal X Y).y)
  | left (j : Job) (i : X) :
      Source (((formal X Y).two j (P.l i))⁻¹ * (formal X Y).one j.slots.1 i)
  | right (j : Job) (i : X) :
      Source (((formal X Y).two j (P.r i))⁻¹ * (formal X Y).one j.slots.2.1 i)
  | merge (j : Job) (i : X) :
      Source (((formal X Y).two j (P.m i))⁻¹ * (formal X Y).one j.slots.2.2 i)
  | rel (j : Job) (e : FreeGroup Y × FreeGroup Y) (he : e ∈ P.v) :
      Source (FreeGroup.lift ((formal X Y).two j) e.2)

lemma source_tags : P.Tags (formal X Y) P.Source :=
  ⟨.x,.y,fun j => ⟨.left j,.right j,.merge j,.rel j⟩⟩

def defectRule (j : Job) : Rule where
  Alphabet := Symbol X Y
  before := P.Sdefect ((formal X Y).one j.slots.1) ((formal X Y).one j.slots.2.1)
    ((formal X Y).one j.slots.2.2)
  after := P.call (formal X Y) j
  law := by rw [Sdefect,val_append,val_append,val_rev]; exact (P.call_val _ j).symm

def startRule : Rule where
  Alphabet := Symbol X Y
  before := []
  after := rev (P.call (formal X Y) .unit) ++ P.single (formal X Y) .unit
  law := by rw [val_append,val_rev,P.unit_val,inv_mul_cancel]; rfl

def carryRule : Rule where
  Alphabet := Symbol X Y
  before := P.single (formal X Y) .start ++ [((formal X Y).x,(formal X Y).y)]
  after := P.collected (formal X Y) ++ P.single (formal X Y) .finish
  law := (P.collect_val _).symm

def stopRule : Rule where
  Alphabet := Symbol X Y
  before := P.single (formal X Y) .unit
  after := P.call (formal X Y) .unit
  law := (P.unit_val _).symm

lemma carry_width : P.carryRule.width = 2 + 8*P.cost + P.u.length := by
  rw [Rule.width,carryRule]
  simp only [List.length_append,List.length_cons,List.length_nil,P.length_single,P.length_collected]
  omega

lemma start_width : P.startRule.width = P.cost + P.u.length := by
  rw [Rule.width,startRule]
  simp only [List.length_append,List.length_nil,P.length_single,P.length_call,rev_length]
  omega

lemma stop_width : P.stopRule.width = P.cost := by
  rw [Rule.width,stopRule]
  simp only [P.length_single,P.length_call,cost]
  omega

lemma eval_single (d : Data X Y G) (i : Place) :
    onWord (FreeGroup.lift d.assign) (P.single (formal X Y) i) = P.single d i := by
  rw [single,S,on_comp]
  have e : FreeGroup.lift d.assign ∘ (formal X Y).one i = d.one i := by
    funext t
    exact FreeGroup.lift_apply_of
  rw [e]
  rfl

lemma eval_pair (d : Data X Y G) :
    onWord (FreeGroup.lift d.assign) [((formal X Y).x,(formal X Y).y)] = [(d.x,d.y)] := by
  simp [onWord,formal,Data.assign]

def output (d : Data X Y G) :=
  onWord (FreeGroup.lift d.assign) (P.collected (formal X Y))

def unitOutput (d : Data X Y G) :=
  onWord (FreeGroup.lift d.assign) (P.call (formal X Y) .unit)

lemma output_length (d : Data X Y G) : (P.output d).length = 2+8*P.cost := by
  rw [output,on_length,P.length_collected]

lemma unit_length (d : Data X Y G) : (P.unitOutput d).length = P.cost := by
  rw [unitOutput,on_length,P.length_call]

lemma carry_old (d : Data X Y G) :
    onWord (FreeGroup.lift d.assign) P.carryRule.before = P.single d .start ++ [(d.x,d.y)] := by
  change onWord _ (P.single (formal X Y) _ ++ _) = _
  rw [on_append,P.eval_single,eval_pair]

lemma carry_new (d : Data X Y G) :
    onWord (FreeGroup.lift d.assign) P.carryRule.after = P.output d ++ P.single d .finish := by
  change onWord _ (P.collected (formal X Y) ++ P.single (formal X Y) .finish) = _
  rw [on_append,P.eval_single]
  rfl

lemma start_new (d : Data X Y G) :
    onWord (FreeGroup.lift d.assign) P.startRule.after =
      rev (P.unitOutput d) ++ P.single d .unit := by
  change onWord _ (rev (P.call (formal X Y) .unit) ++ P.single (formal X Y) .unit) = _
  rw [on_append,on_rev,P.eval_single]
  rfl

end Plan
end HaefligerThurston.Hopf.Rewrite
