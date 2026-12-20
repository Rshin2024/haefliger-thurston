import PairedPiece

/-! The internal contraction identity on chains of strictly
positive coefficient dimension. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge


lemma pin_eps {v : Pin I G} (a : x ∈ graded (shape G) h n)
    (e : x ∈ low (Normal G) h n) (u : v ∈ (pack x).support) : eps G (simplex v.2.val) = 0 := by
  have f := full_mem (full_grade a) u
  have q := pin_low e u
  have l : atomOf v ≠ 0 := by
    intro eq
    have t := pack_atom v
    rw [eq,map_zero] at t
    have b := congrArg (fun w => w v) t
    simp at b
  have z : v.1 ∈ (atomOf v).support := by
    rw [atomOf,mem_support_iff,single_eq_same]
    exact fun d => l (by rw [atomOf,d,single_zero])
  have t := low_iff.mp q _ z
  have d : v.2.val.length ≥ 2 := by omega
  generalize v.2.val = w at *
  match w with
  | [] => simp at d
  | [_] => simp at d
  | y::z::zs => exact eps_higher y z zs

lemma piece_eq (a : x ∈ graded (shape G) h n) (e : x ∈ low (Normal G) h n) :
    vert G h (piece h x x) + piece h x (vert G h x) = x := by
  apply pin_eq (f:=(vert G h).comp (piece h x) + (piece h x).comp (vert G h))
    (g:=AddMonoidHom.id _)
  intro t u
  rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    piece,color_val,color_adjacent _ _ u]
  exact coneAt_eq h _ t.1 _ (pin_eps a e u)

def rest (X : Matrix (shape G) h) (x : Col I G) := x - X.d (piece h x x)

lemma rest_gr (X : Matrix (shape G) h) (a : x ∈ graded (shape G) h n) :
    rest X x ∈ graded (shape G) h n :=
  AddSubgroup.sub_mem _ a (X.grade (piece_gr x a))

lemma old_eq (X : Matrix (shape G) h) (a : x ∈ graded (shape G) h n)
    (e : x ∈ low (Normal G) h (k+1)) (p : k+1 ≤ n) (z : X.d x = 0) :
    rest X x ∈ low (Normal G) h k := by
  have t : vert G h x = -extend X.row x := eq_neg_of_add_eq_zero_left z
  have q := piece_eq a (low_mono p e)
  rw [t,map_neg] at q
  have y : rest X x =
      -piece h x (extend X.row x) - extend X.row (piece h x x) := by
    rw [rest,Matrix.d,total,AddMonoidHom.add_apply,←vert,eq_sub_of_add_eq q]
    abel
  rw [y]
  exact AddSubgroup.sub_mem _ (AddSubgroup.neg_mem _ (piece_low _ _ (extension_low X.small e)))
    (extension_low X.small (piece_low _ _ e))

end HaefligerThurston.Wall.Tuples.Paired
