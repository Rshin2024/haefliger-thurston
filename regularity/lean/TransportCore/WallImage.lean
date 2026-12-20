import TransportCore.WallNatural

/-! The image is a unital DG subalgebra. It is enough to apply the
crossing law to homogeneous factors, then use additivity. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


namespace Projector
variable {G H : Type} [Monoid G] [Monoid H]
    (F : Projector G) (P : Projector H)

def fixed (F : Projector X) : AddSubgroup (Normal X) := (F.p - AddMonoidHom.id _).ker
lemma fixed_iff {F : Projector X} {z : Normal X} : z ∈ F.fixed ↔ F.p z = z :=
  sub_eq_zero

lemma fixed_map (F : Projector X) (z : Normal X) : F.p z ∈ F.fixed :=
  fixed_iff.mpr (F.square z)

lemma fixed_simplex (F : Projector X) (x : X) : simplex [x] ∈ F.fixed :=
  fixed_iff.mpr (F.point _)

lemma fixed_boundary {F : Projector X} {z : Normal X} (h : z ∈ F.fixed) : d _ z ∈ F.fixed :=
  fixed_iff.mpr ((F.chain z).symm.trans (congrArg _ (fixed_iff.mp h)))

def Algebra : Prop := ∀ a b : Normal G, product (F.p a) (F.p b) ∈ F.fixed

lemma algebra_unit : (unit G).Algebra :=
  fun _ _ => fixed_iff.mpr rfl

omit [Monoid G] [Monoid H] in
lemma fixed_pair {u : Normal G} {v : Normal H} (a : u ∈ F.fixed) (b : v ∈ P.fixed) :
    pair u v ∈ (join F P).fixed := by
  rw [fixed_iff,join_pair,fixed_iff.mp a,fixed_iff.mp b]

def lmul (b : Normal G) : Normal G →+ Normal G where
  toFun a := product a b
  map_zero' := by simp [product]
  map_add' _ _ := by simp [product]
def rmul (a : Normal G) : Normal G →+ Normal G where
  toFun b := product a b
  map_zero' := by simp [product]
  map_add' _ _ := by simp [product]

lemma mul_add_right (a b c : Normal G) :
    product (a+b) c = product a c + product b c := map_add (lmul c) a b
lemma mul_add_left (a b c : Normal G) :
    product c (a+b) = product c a + product c b := map_add (rmul c) a b

lemma pair_multiply (f : F.Algebra) (p : P.Algebra)
    (a : Normal G) (b : Normal H) (x : Normal G) (y : Normal H) :
    product (pair (F.p a) (P.p y)) (pair (F.p x) (P.p b)) ∈ (F.join P).fixed := by
  induction x using normal_induction with
  | zero => simp [product]
  | neg _ ih =>
    rw [map_neg,map_neg,AddMonoidHom.neg_apply,show product _ (-_) =
      -product _ _ from map_neg (rmul _) _]
    exact AddSubgroup.neg_mem _ ih
  | add _ _ ih ik =>
    rw [map_add,map_add,AddMonoidHom.add_apply,mul_add_left]
    exact AddSubgroup.add_mem _ ih ik
  | init g xs =>
    induction y using normal_induction with
    | zero => simp [product]
    | neg _ ih =>
      rw [map_neg,map_neg,show product (-_) _ = -product _ _ from map_neg (lmul _) _]
      exact AddSubgroup.neg_mem _ ih
    | add _ _ ih ik =>
      rw [map_add,map_add,mul_add_right]
      exact AddSubgroup.add_mem _ ih ik
    | init h ys =>
      rw [interchange _ _ (F.deg (gen_degree g xs)) (P.deg (gen_degree h ys))]
      exact sign_mem _ (fixed_pair F P (f _ _) (p _ _))

lemma algebra_join (f : F.Algebra) (p : P.Algebra) : (F.join P).Algebra := by
  intro x y
  have k (a b) : product (pair (F.p a) (P.p b)) ((F.join P).p y) ∈ (F.join P).fixed :=
    weave_generates F P ((F.join P).fixed.comap (rmul (pair (F.p a) (P.p b))))
      (fun u v => pair_multiply F P f p a v u b) y
  exact weave_generates F P ((F.join P).fixed.comap (lmul ((F.join P).p y))) k x

end Projector
end FiniteOrderTools.Refinement.Tuples
