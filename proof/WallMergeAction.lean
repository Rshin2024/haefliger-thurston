import WallMerge

/-! Homogeneity and the Koszul sign for multiplying on the right. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Tensor
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {F G I J : Type} [Monoid F] [Monoid G] {n m k p : ℕ}
    {V : Type} [AddCommGroup V] {h : I → ℕ} {l : J → ℕ}


variable {x : Col I F} {y : Col J G} {a : Normal F} {b : Normal G}

def ht (h : I → ℕ) (l : J → ℕ) (t : I × J) := h t.1 + l t.2

lemma merge_grade (u : x ∈ graded (shape F) h n) (v : y ∈ graded (shape G) l m) :
    merge l x y ∈ graded (shape (F × G)) (ht h l) (n+m) := by
  change ((AddMonoidHom.eval y).comp (merge l)) x ∈ _
  apply column_mem
  intro i hi
  obtain ⟨p,w⟩ := degree_entry u _ hi
  change merge l (single i (x i)) y ∈ _
  apply column_mem
  intro j hj
  obtain ⟨q,r⟩ := degree_entry v _ hj
  rw [merge_atom _ _ _ w]
  exact sign_mem _ (single_degree _ _ (by dsimp [ht];omega) (pair_level w r))

lemma merge_act_cell (l : J → ℕ) (i : I) (j : J) (x : Normal F) {y : Normal G}
    (b : Normal G) (ha : a ∈ level F n) (hy : y ∈ level G m) :
    act (pair a b) (merge l (single i x) (single j y)) =
      sign _ ((l j + m)*n) (merge l (act a (single i x)) (act b (single j y))) := by
  induction x using normal_induction with
  | zero => simp
  | neg _ ih => simp only [single_neg,map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [single_add,map_add,AddMonoidHom.add_apply,ih,ik]
  | init z zs =>
    have hx := gen_degree z zs
    have t : simplex (z::zs)*a ∈ level F (zs.length+n) := (shape F).mul hx ha
    rw [merge_atom l i j hx,sign_natural,act_single,act_single,act_single,merge_atom l i j t,
      show pair (simplex (z::zs)) y * pair a b =
        sign _ (m*n) (pair (simplex (z::zs)*a) (y*b)) from interchange _ _ ha hy]
    rw [←singleAddHom_apply,sign_natural]
    rw [add_mul,mul_add,Grading.sign_compose,Grading.sign_compose,
      sign_commute _ (l j*zs.length) (l j*n),sign_commute _ (m*n) (l j*n),sign_twice,
      sign_commute _ (m*n) (l j*zs.length)]
    rfl

theorem merge_act (x : Col I F) (b : Normal G) (ha : a ∈ level F n)
    (hy : y ∈ graded (shape G) l m) :
    act (pair a b) (merge l x y) =
      sign _ (m*n) (merge l (act a x) (act b y)) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i x u _ _ ih =>
    rw [map_add,AddMonoidHom.add_apply,map_add,ih,map_add (act a),map_add (merge l),
      AddMonoidHom.add_apply,map_add (sign _ _)]
    congr 1
    change ((act (pair a b)).comp (merge l (single i x))) y =
      ((sign _ (m*n)).comp ((merge l (act a (single i x))).comp (act b))) y
    apply column_eq
    intro j hj
    obtain ⟨v,e⟩ := degree_entry hy j hj
    have r := merge_act_cell l i j x b ha e
    rw [Nat.add_sub_of_le v] at r
    exact r

end HaefligerThurston.Wall.Tuples.Tensor
