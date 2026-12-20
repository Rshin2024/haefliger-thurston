import TransportCore.PathsPosStart

/-!
# Total differential on positioned rows

Position degree q means a nonempty tuple of length q+1. The ordinary
differential then has sign (-1)^q. On the empty tuple its sign is
minus, so the augmented version still squares to zero.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Pos.Stage
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Classical

variable {X A : Type} [AddCommGroup A] {r q w D R : ℕ} {M : ℕ → ℕ}

def orient (X A : Type) [AddCommGroup A] : Row X A →+ Row X A :=
  liftAddHom fun l => (singleAddHom l).comp (sign A (l.length+1))

lemma orient_one (l : List X) (x : A) :
    orient X A (single l x) = sign _ (l.length+1) (single l x) := by
  rw [orient,liftAddHom_apply_single,AddMonoidHom.comp_apply,sign_natural];rfl

lemma orient_vertical (f : A →+ A) (z : Row X A) :
    vertical X f (orient X A z) = orient X A (vertical X f z) := by
  apply each_eq ((vertical X f).comp (orient X A)) ((orient X A).comp (vertical X f))
  intro l _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,orient_one,sign_natural,
    vertical_single,orient_one]

lemma orient_face (l : List X) (x : A) :
    orient X A (attach x (Tuples.faces l)) = sign _ l.length (attach x (Tuples.faces l)) := by
  refine eq_words (faces_words l) ((orient X A).comp (attach x))
    ((sign _ l.length).comp (attach x)) ?_
  intro v h
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,attach_word,orient_one,h.length]

lemma orient_anti (z : Row X A) :
    pos X A (orient X A z) = -orient X A (pos X A z) := by
  apply each_eq ((pos X A).comp (orient X A)) (-((orient X A).comp (pos X A)))
  intro l _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.neg_apply,AddMonoidHom.comp_apply,orient_one,
    sign_natural,pos_single,orient_face,sign_succ]

lemma orient_cost {k m : ℕ} {b : Budget Address} {P : A → Prop} {x : Row Address A}
    (e : Cost (Located k R m q) P b x) : orient Address A x = sign _ q x := by
  induction e with
  | zero => simp
  | one h => rw [gen,orient_one,h.1.1,sign_succ,sign_succ,neg_neg]
  | add _ _ h k => rw [map_add,h,k,map_add]
  | neg _ h => rw [map_neg,h,map_neg]
  | raise _ _ ih => exact ih

def turn (X A : Type) [AddCommGroup A] : Family X A →+ Family X A where
  toFun z i := orient X A (z i)
  map_zero' := by funext;simp
  map_add' := by intros;funext;simp

lemma turn_eval (x : Family X A) (i : ℕ) : turn X A x i = orient X A (x i) := rfl

lemma turn_anti (x : Family X A) :
    faces X A (turn X A x) = -turn X A (faces X A x) :=
  funext fun _ => orient_anti _

lemma turn_signed {x : Family Address A} {P : ℕ → A → Prop}
    (e : ∀ i, Bound i R (M i) q D (P i) (x i)) :
    turn Address A x = sign _ q x := by
  funext i
  rw [turn_eval,orient_cost (e i)]
  exact sign_natural q (Pi.evalAddMonoidHom _ i) x |>.symm

variable (S : Stage A)

def total (X : Type) : Family X A →+ Family X A := faces X A + (turn X A).comp (S.delta X)

lemma total_eval (x : Family X A) :
    S.total X x = faces X A x + turn X A (S.delta X x) := rfl

lemma turn_delta (x : Family X A) :
    S.delta X (turn X A x) = turn X A (S.delta X x) := by
  funext k
  rw [turn_eval,delta_eval,delta_eval,map_sum]
  exact Finset.sum_congr rfl fun i _ => orient_vertical _ _

lemma total_sq {x : Family X A} (e : S.delta X (S.delta X x) = 0) :
    S.total X (S.total X x) = 0 := by
  rw [S.total_eval,S.total_eval,map_add,map_add,faces_sq,zero_add,turn_anti,S.faces_delta,
    S.turn_delta,e,map_zero,add_zero,neg_add_cancel]

lemma total_ready {x : Family Address A} (e : S.Ready r q R D M x) :
    S.total Address x = faces Address A x + sign _ q (S.delta Address x) := by
  rw [S.total_eval]
  cases r with
  | zero => rw [S.delta_bottom (S.ready_at e),map_zero,map_zero]
  | succ r => rw [turn_signed (P:=fun i => S.face i r) (S.delta_next e)]

end FiniteOrderTools.Paths.Pos.Stage
