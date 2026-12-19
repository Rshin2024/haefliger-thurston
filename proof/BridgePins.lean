import BridgeCoordinates

/-! Expansion and restriction to the genuine surviving terms. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor
variable {G I J V : Type} [AddCommGroup V] {n m k r : ℕ}
open scoped Classical

variable {x y : Col I G} {t : Pin I G}


lemma on_all (f : Col I G →+ V) (x : Col I G) :
    onPins (fun t => f (atomOf t)) x = f x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i a _ _ ne ih =>
    rw [map_add,map_add,ih]
    congr 1
    clear ne
    induction a using normal_induction with
    | zero => simp
    | neg _ ih => rw [single_neg,map_neg,map_neg,ih]
    | add _ _ ih ik => rw [single_add,map_add,map_add,ih,ik]
    | init g gs =>
      by_cases h : Clear (g::gs)
      · exact on_atom _ (i,⟨_,h⟩)
      · rw [removed_zero h,single_zero,map_zero,map_zero]

lemma unpack (x : Col I G) :
    ∑ t ∈ (pack x).support, pack x t • atomOf t = x :=
  on_all (AddMonoidHom.id _) x

lemma pin_eq {f g : Col I G →+ V}
    (e : ∀ t ∈ (pack x).support, f (atomOf t) = g (atomOf t)) :
    f x = g x := by
  conv_lhs => rw [←unpack x,map_sum]
  conv_rhs => rw [←unpack x,map_sum]
  exact Finset.sum_congr rfl fun t a => by rw [map_zsmul,map_zsmul,e t a]

lemma pin_mem {P : AddSubgroup V} {f : Col I G →+ V}
    (e : ∀ t ∈ (pack x).support, f (atomOf t) ∈ P) : f x ∈ P := by
  rw [←unpack x,map_sum]
  apply sum_mem
  intro t a
  rw [map_zsmul];exact P.zsmul_mem (e t a) _

lemma pin_union (x y : Col I G) :
    (pack (x+y)).support ⊆ (pack x).support ∪ (pack y).support := by
  rw [map_add];exact support_add

lemma pin_single {i : I} {l : List G} (e : t ∈ (pack (single i (simplex l))).support) :
    t.1 = i ∧ t.2.val = l := by
  by_cases g : Clear l
  · change t ∈ (pack (atomOf (i,⟨l,g⟩))).support at e
    rw [pack_atom,support_single _ one_ne_zero,Finset.mem_singleton] at e
    subst t
    exact ⟨rfl,rfl⟩
  · simp [removed_zero g] at e

end HaefligerThurston.Wall.Tuples.Bridge
