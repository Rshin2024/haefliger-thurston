import WallRelative

/-! Inserting a new free column over one old generator. -/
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


def col (i : I) : (J →₀ U) →+ ((I × J) →₀ U) :=
  liftAddHom (fun j => singleAddHom (i,j))

def parallel (f : I → (J →₀ U) →+ V) : ((I × J) →₀ U) →+ V :=
  liftAddHom (fun a => (f a.1).comp (singleAddHom a.2))

lemma col_single (i : I) (j : J) (a : U) : col i (single j a) = single (i,j) a :=
  liftAddHom_apply_single _ _ _

lemma parallel_single (f : I → (J →₀ U) →+ V) (i : I) (j : J) (a : U) :
    parallel f (single (i,j) a) = f i (single j a) :=
  liftAddHom_apply_single _ _ _

lemma parallel_col (f : I → (J →₀ U) →+ V) (i : I) (x : J →₀ U) :
    parallel f (col i x) = f i x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add j v _ _ _ ih => rw [map_add,map_add,col_single,parallel_single,ih,map_add]

lemma columnwise {f g : ((I × J) →₀ U) →+ V}
    (e : ∀ i (z : J →₀ U), f (col i z) = g (col i z)) (x : (I × J) →₀ U) :
    f x = g x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add a y _ _ _ ih =>
    obtain ⟨i,j⟩ := a
    rw [map_add,map_add,ih,←col_single,e]

lemma act_col (i : I) (a : Normal G) (z : Col J G) :
    Wall.act a (col i z) = col i (Wall.act a z) := by
  induction z using Finsupp.induction with
  | zero => simp
  | single_add j u _ _ _ ih => rw [map_add,map_add,ih,col_single,act_single,map_add,act_single,
      map_add,col_single]

def old (h : I → ℕ) (a : I × J) := h a.1

lemma col_grade (h : I → ℕ) (i : I) (a : z ∈ graded (shape G) l n) :
    col i z ∈ graded (shape G) (ht h l) (h i+n) := by
  apply column_mem
  intro j hj
  obtain ⟨k,e⟩ := degree_entry a j hj
  rw [col_single]
  exact single_degree _ _ (by dsimp [ht];omega) e

lemma col_low (h : I → ℕ) (i : I) (a : z ∈ low (Normal G) l n) :
    col i z ∈ low (Normal G) (ht h l) (h i+n) := by
  apply column_mem
  intro j hj
  rw [col_single]
  exact single_low _ (Nat.add_lt_add_left (low_iff.mp a j hj) _)

lemma col_old (a : h i < n) (z : Col J G) :
    col i z ∈ low (Normal G) (old h) n := by
  apply column_mem
  intro j _
  rw [col_single]
  exact single_low _ a

end Relative
end HaefligerThurston.Wall.Tuples
