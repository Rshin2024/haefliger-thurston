import WallRelativeMaps

/-! Grading and the filtration by old generators. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

namespace Relative
variable {U V : Type} [AddCommGroup U] [AddCommGroup V]
    {x : Col (I × J) G} {z : Col J G} {y : Col I B} {i : I} {j : J}
    (b : Relative φ X)


lemma drop_grade (a : x ∈ graded (shape G) (ht h l) n) :
    b.drop x ∈ graded (shape B) h n := by
  apply column_mem
  rintro ⟨i,j⟩ u
  by_cases e : j=b.root.at0
  · subst j
    obtain ⟨k,s⟩ := degree_entry a _ u
    simp only [ht,b.root.low0,Nat.add_zero] at k s
    rw [drop_point]
    exact single_degree _ _ (Nat.add_sub_of_le k) (φ.deg s)
  · rw [drop_away _ _ e];exact AddSubgroup.zero_mem _

lemma place_grade (a : y ∈ graded (shape B) h n) :
    b.place y ∈ graded (shape G) (ht h l) n := by
  apply column_mem
  intro i hi
  obtain ⟨v,w⟩ := degree_entry a _ hi
  rw [place_single]
  have t := col_grade h i (b.grade w)
  rwa [Nat.add_sub_of_le v] at t

lemma place_old (a : y ∈ low (Normal B) h r) :
    b.place y ∈ low (Normal G) (old h) r := by
  apply column_mem
  intro i hi
  rw [place_single]
  exact col_old (low_iff.mp a i hi) _

def rise (h : I → ℕ) : Col (I × J) G →+ Col (I × J) G :=
  parallel fun i => (sign _ (h i)).comp ((col i).comp b.H)

lemma rise_col (h : I → ℕ) (i : I) (z : Col J G) :
    b.rise h (col i z) = sign _ (h i) (col i (b.H z)) := by
  rw [rise,parallel_col];rfl

lemma rise_old (a : x ∈ low (Normal G) (old h) r) :
    b.rise h x ∈ low (Normal G) (old h) r := by
  apply column_mem
  rintro ⟨i,j⟩ v
  rw [←col_single,rise_col]
  exact sign_mem _ (col_old (show h i < r from low_iff.mp a _ v) _)

lemma rise_grade (a : x ∈ graded (shape G) (ht h l) n) :
    b.rise h x ∈ graded (shape G) (ht h l) (n+1) := by
  apply column_mem
  rintro ⟨i,j⟩ v
  obtain ⟨g,u⟩ := degree_entry a _ v
  dsimp only [ht] at g u
  rw [←col_single,rise_col]
  have t := col_grade h i (b.degree
    (single_degree (shape G) l (i:=j) (n:=n-h i) (by omega) u))
  rw [show h i+(n-h i+1)=n+1 by omega] at t
  exact sign_mem _ t

lemma drop_rise (h : I → ℕ) (x : Col (I × J) G) : b.drop (b.rise h x) = 0 := by
  change (b.drop.comp (b.rise h)) x = (0 : Col _ _ →+ Col I B) x
  apply columnwise
  intro i z
  rw [AddMonoidHom.comp_apply,rise_col,sign_natural,drop_col,b.stay,
    single_zero,map_zero,AddMonoidHom.zero_apply]

end Relative
end HaefligerThurston.Wall.Tuples
