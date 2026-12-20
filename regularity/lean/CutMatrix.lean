import CutDegree

/-! The two parts of the tensor differential anticommute. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable {f : Col B I M →+ Col B I M} {g : (I →₀ M) →+ (I →₀ M)}

def Formula (f : Col B I M →+ Col B I M) (g : (I →₀ M) →+ (I →₀ M)) :=
  ∀ l x, f (line l x) = cross (faces l) x + line l (sign _ l.length (g x))

lemma Formula.of_one (e : ∀ (l : List B) (i : I) (z : M),
    f (single (l,i) z) =
      cross (faces l) (single i z) + line l (sign _ l.length (g (single i z)))) :
    Formula f g := by
  intro l x
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i z x _ _ ih =>
    rw [map_add,map_add,ih,line_one,e,map_add,map_add,map_add,map_add,add_add_add_comm]

lemma Formula.faces_op (u : Formula f g) (l : List B) (x : I →₀ M) :
    f (cross (faces l) x) = -cross (faces l) (sign _ l.length (g x)) := by
  let k : Raw B →+ Col B I M :=
    (tensor x).comp (boundary B) - tensor (sign _ l.length (g x))
  have a : f (cross (faces l) x) = k (faces l) := by
    apply face_rule
    intro t ht
    dsimp only [k]
    rw [u t,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,boundary_word,tensor_word,
      ←ht.length,sign_succ,map_neg,sub_neg_eq_add]
    rfl
  rw [a]
  dsimp only [k]
  rw [AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,boundary_faces,map_zero,zero_sub]
  rfl

lemma Formula.square (u : Formula f g) (e : ∀ x, g (g x) = 0) (l : List B) (x : I →₀ M) :
    f (f (line l x)) = 0 := by
  rw [u l,map_add,u.faces_op,u l,sign_natural _ g,e,map_zero,map_zero,map_zero,add_zero,
    neg_add_cancel]

def diff (X : Matrix L h) : Col B I A →+ Col B I A := total D (degree h) (row X)

lemma sign_single (m : ℕ) (i : I) (z : M) : sign _ m (single i z) = single i (sign _ m z) :=
  (sign_natural m (singleAddHom i) z).symm

lemma diff_formula (X : Matrix L h) : Formula (diff (B:=B) X) X.d := by
  apply Formula.of_one
  intro l i z
  rw [diff,total_single,row]
  dsimp only [degree]
  rw [map_add,cross_right,act_single,one_mul,←place_right,Matrix.d,total_single,
    map_add (sign _ _),map_add,sign_single,line_one,
    signed_sum,sign_natural _ (act z),add_left_comm]

lemma flat (X : Matrix L h) (i : All B I) : diff X (row X i) = 0 := by
  obtain ⟨l,i⟩ := i
  have a := (diff_formula (B:=B) X).square X.square l (single i 1)
  rw [line_one,show diff X (single (l,i) 1) = row X (l,i) from total_basis _ _ _ _] at a
  exact a

def matrix (X : Matrix L h) (B : Type) : Matrix L (degree (B:=B) h) where
  row := row X
  small := small X
  homogeneous := homogeneous X
  flat := flat X

end HaefligerThurston.Cut
