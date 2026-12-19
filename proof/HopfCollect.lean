import HopfDefect

/-!
# Process one original pair while retaining one pending prefix

Seven calls suffice. The unit call occurs twice, one inverse call is
used for each of the two generators, and the four letters are merged
successively. The next rule never conjugates a previously collected pair.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Rewrite
open Summation
open scoped commutatorElement

inductive Place
  | unit | x | y | ix | iy | start | px | pxy | pxyi | finish

inductive Job
  | unit | ix | iy | first | second | third | fourth

def Job.slots : Job → Place × Place × Place
  | .unit => (.unit,.unit,.unit)
  | .ix => (.x,.ix,.unit)
  | .iy => (.y,.iy,.unit)
  | .first => (.start,.x,.px)
  | .second => (.px,.y,.pxy)
  | .third => (.pxy,.ix,.pxyi)
  | .fourth => (.pxyi,.iy,.finish)

variable {G X Y : Type} [Group G]

def args (p x y : G) : Place → G
  | .unit => 1
  | .x => x
  | .y => y
  | .ix => x⁻¹
  | .iy => y⁻¹
  | .start => p
  | .px => p*x
  | .pxy => p*x*y
  | .pxyi => p*x*y*x⁻¹
  | .finish => p*⁅x,y⁆

theorem slots_mul (p x y : G) (j : Job) :
    args p x y j.slots.1 * args p x y j.slots.2.1 = args p x y j.slots.2.2 := by
  cases j <;> simp [Job.slots,args,commutatorElement_def,mul_assoc]

/-- A free environment or a concrete environment. Repeated calls use
the same letters. -/
structure Data (X Y G : Type) where
  x : G
  y : G
  one : Place → X → G
  two : Job → Y → G

namespace Plan
variable (P : Plan X Y) (d : Data X Y G)

def single (i : Place) := P.S (d.one i)

def call (j : Job) := P.D (d.one j.slots.1) (d.one j.slots.2.1) (d.one j.slots.2.2) (d.two j)

lemma call_val (j : Job) :
    val (P.call d j) = val (P.single d j.slots.1) * val (P.single d j.slots.2.1) *
      (val (P.single d j.slots.2.2))⁻¹ := P.exact_defect _ _ _ _

lemma unit_val : val (P.call d .unit) = val (P.single d .unit) := by
  rw [P.call_val,Job.slots]
  exact mul_inv_cancel_right _ _

def block : Word G :=
  P.call d .first ++ P.call d .second ++ P.call d .third ++
    conjugate (val (P.single d .pxyi)) (rev (P.call d .unit) ++ rev (P.call d .ix)) ++
    P.call d .fourth ++
    conjugate (val (P.single d .finish)) (rev (P.call d .unit) ++ rev (P.call d .iy))

lemma block_val :
    val (P.block d) * val (P.single d .finish) =
      val (P.single d .start) * ⁅val (P.single d .x),val (P.single d .y)⁆ := by
  simp only [block,val_append,val_conjugate,val_rev,P.unit_val,P.call_val,Job.slots,
    commutatorElement_def]
  group

def collected : Word G :=
  conjugate (val (P.single d .start)) (errors (val (P.single d .x)) d.x
    (val (P.single d .y)) d.y) ++ P.block d

theorem collect_val :
    val (P.collected d ++ P.single d .finish) =
      val (P.single d .start ++ [(d.x,d.y)]) := by
  rw [collected,val_append,val_append,val_append,val_conjugate,mul_assoc,P.block_val,
    val_singleton,← errors_val (val (P.single d .x)) d.x (val (P.single d .y)) d.y]
  group

@[simp] lemma length_call (j : Job) : (P.call d j).length = P.cost := P.length_D _ _ _ _

omit [Group G] in
@[simp] lemma length_single (i : Place) : (P.single d i).length = P.u.length := on_length _ _

@[simp] lemma length_collected : (P.collected d).length = 2 + 8*P.cost := by
  simp only [collected,block,List.length_append,conjugate_length,rev_length,P.length_call,errors,
    List.length_cons,List.length_nil]
  omega

structure Tags (T : G → Prop) : Prop where
  x : T ((val (P.single d .x))⁻¹ * d.x)
  y : T ((val (P.single d .y))⁻¹ * d.y)
  calls : ∀ j : Job, P.Call T (d.one j.slots.1) (d.one j.slots.2.1)
    (d.one j.slots.2.2) (d.two j)

lemma mixed_call {T : G → Prop} (h : P.Tags d T) (j : Job) : Mixed T (P.call d j) :=
  P.mixed_D (h.calls j)

theorem mixed_collected {T : G → Prop} (h : P.Tags d T) : Mixed T (P.collected d) := by
  have a := P.mixed_call d h
  have b (j : Job) (g : G) := ((a .unit).inverse.append (a j).inverse).conj g
  refine ((errors_mixed h.x h.y).conj _).append ?_
  exact (((((a .first).append (a .second)).append (a .third)).append
    (b .ix _)).append (a .fourth)).append (b .iy _)

end Plan
end HaefligerThurston.Hopf.Rewrite
