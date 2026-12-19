import PlusGermSystem
import GermStringsLink

/-!
# The linear and germ actions and the positive derivative

The positive germ nerve is the subspace whose arrows have positive
Jacobian determinant. The corresponding target has only positive
linear arrows.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology ContDiff
open Nerve
variable {n k : ℕ}

def reframe (U : IX k → G n) (A : Lists (G n) k) : Lists (G n) k where
  val i j := U j * A.val i j * (U i)⁻¹
  property := by
    constructor
    · intro i
      rw [A.property.identity,mul_one,mul_inv_cancel]
    · intro i j l
      rw [A.property.product i j l]
      simp only [mul_assoc,inv_mul_cancel_left]

def linearSystem (n : ℕ) : System n where
  D := bar (G n)
  linear := ⟨fun _ => ContinuousMap.id _,fun _ _ _ => rfl⟩
  act _ := reframe
  act_cont k U := by
    apply Continuous.subtype_mk
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have c : Continuous (fun A : Lists (G n) k => A.val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    exact ((continuous_const (y:=U j)).mul c).mul (continuous_const (y:=(U i)⁻¹))
  act_one _ A := by
    apply Subtype.ext
    funext i j
    simp [reframe]
  act_face _ _ _ _ := rfl
  act_linear _ _ _ _ _ := rfl

def chart (M : G n) : Chart (Model n) :=
  let e := ContinuousLinearEquiv.ofUnit M
  ⟨e.toHomeomorph.toOpenPartialHomeomorph,e.contDiff.contDiffOn,e.symm.contDiff.contDiffOn⟩

def link (M : G n) (x : Model n) : Link x (M.val x) :=
  ⟨germ (chart M) x (Set.mem_univ _),rfl,rfl⟩

lemma link_one (x : Model n) : link 1 x = Link.stay x :=
  Link.ext (germ_eq.mpr ⟨rfl,Filter.EventuallyEq.rfl⟩)

lemma link_cont (M : G n) : Continuous (fun x => (link M x).val) :=
  (sheet_continuous (chart M)).comp
    (continuous_id.subtype_mk (fun x => Set.mem_univ x))

lemma link_derivative (M : G n) (x : Model n) : derivative (link M x).val = M :=
  Units.ext M.val.hasFDerivAt.fderiv

def edgeOf (A : Strings (Model n) k) (i j : IX k) :
    Link (A.val.1 i) (A.val.1 j) :=
  ⟨A.val.2 i j,A.property.source _ _,A.property.target _ _⟩

lemma edgeOf_self (A : Strings (Model n) k) (i : IX k) :
    edgeOf A i i = Link.stay (A.val.1 i) := Link.ext (A.property.identity i)

lemma edgeOf_product (A : Strings (Model n) k) (i j l : IX k) :
    (edgeOf A i j).follow (edgeOf A j l) = edgeOf A i l :=
  Link.ext (unique_product ((edgeOf A i j).witness (edgeOf A j l)) (A.property.product i j l))

def switched (U : IX k → G n) (A : Strings (Model n) k) (i j : IX k) :
    Link ((U i).val (A.val.1 i)) ((U j).val (A.val.1 j)) :=
  ((link (U i) _).rev.follow (edgeOf A i j)).follow (link (U j) _)

lemma at_end {x y : Model n} (a : Link x y) : a.follow (Link.stay y) = a := by
  obtain ⟨a,rfl,rfl⟩ := a
  exact Link.ext (comp_unit a)

lemma switched_self (U : IX k → G n) (A : Strings (Model n) k) (i : IX k) :
    switched U A i i = Link.stay _ := by
  rw [switched,edgeOf_self,at_end,Link.rev_follow]

lemma switched_product (U : IX k → G n) (A : Strings (Model n) k) (i j l : IX k) :
    (switched U A i j).follow (switched U A j l) = switched U A i l := by
  let a := link (U i) (A.val.1 i)
  let b := link (U j) (A.val.1 j)
  unfold switched
  rw [Link.assoc,← Link.assoc b,← Link.assoc b,Link.follow_rev,Link.stay_follow,
    ← Link.assoc,Link.assoc a.rev,edgeOf_product]

def actGerm (U : IX k → G n) (A : Strings (Model n) k) : Strings (Model n) k where
  val := (fun i => (U i).val (A.val.1 i),fun i j => (switched U A i j).val)
  property := by
    refine ⟨fun i j => (switched U A i j).start,fun i j => (switched U A i j).finish,
      fun i => congrArg Link.val (switched_self U A i),?_⟩
    intro i j l
    have e := (switched U A i j).witness (switched U A j l)
    rw [switched_product] at e
    exact e

lemma act_continuous (U : IX k → G n) : Continuous (actGerm U) := by
  apply Continuous.subtype_mk
  have hv (i : IX k) : Continuous (fun A : Strings (Model n) k => A.val.1 i) :=
    (continuous_apply i).comp continuous_subtype_val.fst
  have hl (i : IX k) : Continuous (fun A : Strings (Model n) k =>
      (link (U i) (A.val.1 i)).val) := (link_cont _).comp (hv i)
  refine (continuous_pi fun i => (U i).val.continuous.comp (hv i)).prodMk
    (continuous_pi fun i => continuous_pi fun j => ?_)
  have he : Continuous (fun A : Strings (Model n) k => (edgeOf A i j).val) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val.snd)
  exact Link.follow_cont (q:=fun A => A.val.1 j) (a:=fun A => (link (U i) _).rev.follow (edgeOf A i j))
    (b:=fun A => link (U j) (A.val.1 j))
    (Link.follow_cont (q:=fun A => A.val.1 i) (a:=fun A => (link (U i) (A.val.1 i)).rev) (b:=fun A => edgeOf A i j)
      (continuous_inverse.comp (hl i)) he) (hl j)

lemma act_identity (A : Strings (Model n) k) : actGerm (fun _ => 1) A = A := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun i => funext fun j => ?_)
  change (switched (fun _ => 1) A i j).val = _
  unfold switched
  simp only [link_one]
  have s (x : Model n) : (Link.stay x).rev = Link.stay x :=
    (at_end (Link.stay x).rev).symm.trans (Link.rev_follow (Link.stay x))
  change (((Link.stay (A.val.1 i)).rev.follow (edgeOf A i j)).follow
    (Link.stay (A.val.1 j))).val = _
  rw [s,Link.stay_follow,at_end]
  rfl

lemma switched_derivative (U : IX k → G n) (A : Strings (Model n) k) (i j : IX k) :
    derivative (switched U A i j).val = U j * derivative (A.val.2 i j) * (U i)⁻¹ := by
  unfold switched Link.follow Link.rev
  simp only [derivative_comp,derivative_inverse,link_derivative,mul_assoc]
  rfl

def germSystem (n : ℕ) : System n where
  D := gamma (Model n)
  linear := normal (Model n)
  act _ := actGerm
  act_cont _ := act_continuous
  act_one _ := act_identity
  act_face _ _ _ _ := rfl
  act_linear _ := switched_derivative

end HaefligerThurston.Geometric.Plus
