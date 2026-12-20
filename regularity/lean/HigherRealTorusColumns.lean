import HigherRealTorusMix
import PairedClasses

/-! Projection onto one old matrix degree. The coefficient operator
includes the sign of the vertical differential. -/

noncomputable section
namespace HaefligerThurston.Prelim
open Finsupp Refinement Refinement.Tuples Wall Wall.Tuples Wall.Tuples.Tensor
open Wall.Tuples.Paired Wall.Tuples.Coords

variable {G I : Type} [Group G] {h : I → ℕ} {p s n k M : ℕ}
    {U V W : Set G} {R T Z : Set (G × G)} {S : Set I}
    {X : Matrix (shape G) h} {i : I} {x y : Col I G}

lemma classes_at (i : I) : Invariant (classes.comp (singleAddHom (M:=Normal G) i)) := by
  intro a v
  change classes (atList i _) = classes (atList i v)
  rw [← move_list,shifted]

lemma same_class (X : Matrix (shape G) h) (e : classes x = classes y) :
    classes (X.d x) = classes (X.d y) := by
  rw [← sub_eq_zero,← map_sub,← map_sub]
  apply zeroed (matrix_right X)
  rw [map_sub,e,sub_self]

def atHeight (h : I → ℕ) (s : ℕ) (f : Normal G →+ Normal G) : Col I G →+ Col I G :=
  Wall.diag fun i => if h i = s then (sign _ (h i)).comp f else 0

lemma height_on (f : Normal G →+ Normal G) (e : h i = s) (a : Normal G) :
    atHeight h s f (single i a) = sign _ (h i) (single i (f a)) := by
  rw [atHeight,diag_single,ite_eq_left e,AddMonoidHom.comp_apply,sign_column]

lemma height_off (f : Normal G →+ Normal G) (e : h i ≠ s) (a : Normal G) :
    atHeight h s f (single i a) = 0 := by
  rw [atHeight,diag_single,ite_eq_right e,AddMonoidHom.zero_apply,single_zero]

lemma height_shift {f : Normal G →+ Normal G}
    (hf : ∀ a v, f (induced (fun x => x*a) v) = f v)
    (g : G) (x : Col I G) :
    atHeight h s f (shift g x) = atHeight h s f x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i a _ _ _ ih =>
    rw [map_add,map_add,map_add,ih,shift,act_single,
      show a * simplex [g] = induced (fun x => x*g) a from product_right ..]
    by_cases e : h i = s
    · rw [height_on _ e,height_on _ e,hf]
    · rw [height_off _ e,height_off _ e]

lemma height_zero {f : Normal G →+ Normal G}
    (hf : ∀ a v, f (induced (fun x => x*a) v) = f v)
    (e : classes x = 0) : atHeight h s f x = 0 := by
  have hh : (translations I G).relations ≤ (atHeight h s f).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨a,u,rfl⟩
    rw [SetLike.mem_coe,AddMonoidHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr (height_shift hf a u)
  exact hh (((translations I G).q_zero _).mp e)

def Cell (h : I → ℕ) (S : Set I) (p : ℕ) (test : ℕ → Prop)
    (P : ℕ → Normal G → Prop) (x : Col I G) :=
  ∃ i ∈ S, test (h i) ∧ ∃ n a, h i + n = p ∧ P n a ∧ x = single i a

abbrev Lower (h : I → ℕ) (S : Set I) (p s : ℕ) (U : Set G) :=
  Cell h S p (· < s) (Hall U)
abbrev Upper (h : I → ℕ) (S : Set I) (p s : ℕ) (T : Set (G × G)) :=
  Cell h S p (fun k => s ≤ k ∧ k < p) (Twin T)
abbrev Applied (h : I → ℕ) (S : Set I) (p s : ℕ) (V : Set G) :=
  Cell h S (p+1) (· = s) (Hall V)

lemma Cell.degree {test : ℕ → Prop} {P : ℕ → Normal G → Prop} (z : Cell h S p test P x)
    (hp : ∀ n a, P n a → a ∈ level G n) : x ∈ graded (shape G) h p := by
  obtain ⟨i,_,_,n,a,e,ha,rfl⟩ := z
  exact single_degree _ _ e (hp _ _ ha)

lemma hall_degree {n : ℕ} {a : Normal G} (h : Hall U n a) : a ∈ level G n := by
  obtain ⟨v,hv,_,rfl⟩ := h
  exact simplex_grade hv

lemma twin_degree {n : ℕ} {a : Normal G} (h : Twin T n a) : a ∈ level G n := by
  obtain ⟨v,hv,_,rfl⟩ := h
  rw [twin_value]
  exact AddSubgroup.sub_mem _ (simplex_grade (by rw [List.length_map,hv]))
    (simplex_grade (by rw [List.length_map,hv]))

lemma terms_eq {A B : Type} [AddCommGroup A] [AddCommGroup B] {P : A → Prop}
    {a : A} (h : Terms P n a) {f g : A →+ B} (e : ∀ x, P x → f x = g x) :
    f a = g a := by
  have z := h.mem (f-g).ker (fun x hx => sub_eq_zero.mpr (e _ hx))
  exact sub_eq_zero.mp z

lemma terms_zero {A B : Type} [AddCommGroup A] [AddCommGroup B] {P : A → Prop}
    {a : A} (h : Terms P n a) {f : A →+ B} (e : ∀ x, P x → f x = 0) :
    f a = 0 := terms_eq h (g:=0) e

end HaefligerThurston.Prelim
