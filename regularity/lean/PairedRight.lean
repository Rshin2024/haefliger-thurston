import PairedPlan

/-! Normalized recipes act equivariantly under constant right
translations on all sums. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge

open Coords
open scoped Classical
variable {i : I} {v u : List G} {a b : G}


abbrev normal (v : List G) := Refinement.Tuples.normalize v

def Right (f : Col I G →+ Col J G) := ∀ a x, f (shift a x) = shift a (f x)

theorem plan_right (f : I → List G → Col J G) : Right (extendPlan f) := by
  intro a x
  apply pin_eq (f:=(extendPlan f).comp (shift a)) (g:=(shift a).comp (extendPlan f))
  rintro ⟨i,⟨v,e⟩⟩ _
  change extendPlan f (shift a (atList i v)) = shift a (extendPlan f (atList i v))
  cases v with
  | nil => simp [at_empty]
  | cons u us =>
    rw [move_list,extend_val,extend_val,last_mul,Refinement.Tuples.normalize_mul,move_twice]

lemma Right.restore {f : Col I G →+ Col J G} (a : Right f) (i : I) (v : List G) :
    f (atList i v) = shift (last v) (f (atList i (normal v))) := by
  rw [←a,normal,move_last]

lemma normal_last (v : List G) : last (normal v) = 1 := normalized_last _

lemma normal_length (v : List G) : (normal v).length = v.length := List.length_map ..

lemma at_degree (h : I → ℕ) (i : I) (g : v.length=m+1) :
    atList i v ∈ graded (shape G) h (h i+m) := single_degree _ _ rfl (simplex_grade g)

lemma list_degree (h : I → ℕ) {i : I} (e : h i+v.length=n+1) :
    atList i v ∈ graded (shape G) h n := by
  cases v with
  | nil => rw [at_empty];exact AddSubgroup.zero_mem _
  | cons x xs =>
    rw [List.length_cons] at e
    exact single_degree _ _ (by omega) (gen_degree x xs)

lemma input_size {t : Pin I G} (e : x ∈ graded (shape G) h n)
    (f : t ∈ (pack x).support) : h t.1 + t.2.val.length=n+1 :=
  full_mem (full_grade e) f

end HaefligerThurston.Wall.Tuples.Paired
