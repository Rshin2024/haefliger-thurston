import PairedHorizontal
import RefinementNormalize

/-! Extension of a non-linear recipe on normalized basis lists to
a map of free modules over the group of constant translations. -/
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

def atList (i : I) (v : List G) := single i (simplex v)

lemma at_empty (i : I) : atList i ([]:List G) = 0 := by rw [atList,simplex_nil,single_zero]

lemma at_removed (i : I) (g : ¬ Clear v) : atList i v = 0 := by
  rw [atList,removed_zero g,single_zero]

lemma move_list (i : I) (a : G) (v : List G) :
    shift a (atList i v) = atList i (v.map (fun t => t*a)) := by
  rw [atList,atList,shift,act_single,
    show simplex v * simplex [a] = induced (fun t => t*a) (simplex v) from product_right ..,
    induced_simplex]

lemma move_last (i : I) (v : List G) : shift (last v) (atList i (Refinement.Tuples.normalize v)) = atList i v := by
  rw [move_list,Refinement.Tuples.normalize,List.map_map]
  simp [Function.comp_def]

lemma move_twice (a b : G) (x : Col I G) : shift b (shift a x) = shift (a*b) x := by
  rw [shift,shift,shift,acted,show simplex [a]*simplex [b] = simplex [a*b] from mix_vertex (·*·) a b]

lemma move_one (x : Col I G) : shift 1 x = x := act_one _

def recipe (f : I → List G → Col J G) (i : I) (v : List G) :=
  if Clear v then f i v else 0

def extendPlan (f : I → List G → Col J G) : Col I G →+ Col J G :=
  onPins (fun t => shift (last t.2.val) (recipe f t.1 (Refinement.Tuples.normalize t.2.val)))

lemma clear_norm (v : List G) : Clear (Refinement.Tuples.normalize v) ↔ Clear v := by
  constructor
  · rintro ⟨d,e⟩
    exact ⟨fun h => d (by rw [h,Refinement.Tuples.normalize,List.map_nil]),fun h => e (h.map _)⟩
  · rintro ⟨d,e⟩
    refine ⟨fun h => d (List.map_eq_nil_iff.mp h),fun u => ?_⟩
    have t := u.map (fun g => g*last v)
    simp [Refinement.Tuples.normalize,Function.comp_def] at t
    exact e t

lemma extend_val (f : I → List G → Col J G) (i : I) (v : List G) :
    extendPlan f (atList i v) = shift (last v) (recipe f i (Refinement.Tuples.normalize v)) := by
  by_cases u : Clear v
  · exact on_atom _ (i,⟨v,u⟩)
  · rw [at_removed _ u,map_zero,recipe,ite_eq_right (mt (clear_norm _).mp u),map_zero]

lemma extend_norm (f : I → List G → Col J G) (i : I) (d : last v = 1) :
    extendPlan f (atList i v) = recipe f i v := by
  rw [extend_val,normalize_fixed d,d,move_one]

end HaefligerThurston.Wall.Tuples.Paired
