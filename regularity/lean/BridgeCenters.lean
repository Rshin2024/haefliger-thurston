import BridgeAcyclic

/-! Translate each old column with the Koszul sign, then select the
translations using only the current boundary. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

namespace Acyclic
variable (L : Acyclic Y)


def startAt (h : I → ℕ) (g : G) : Col (I × J) G →+ Col (I × J) G :=
  parallel fun i => (sign _ (h i)).comp ((col i).comp (L.moveTo g))

lemma start_col (h : I → ℕ) (g : G) (i : I) (y : Col J G) :
    L.startAt h g (col i y) = sign _ (h i) (col i (L.moveTo g y)) := by
  rw [startAt,parallel_col];rfl

lemma start_identity (h : I → ℕ) (g : G) (z : Col (I × J) G) :
    d0 h Y (L.startAt h g z) + L.startAt h g (d0 h Y z) = z := by
  apply columnwise (f:=(d0 h Y).comp (L.startAt h g) + (L.startAt h g).comp (d0 h Y))
    (g:=AddMonoidHom.id _)
  intro i y
  rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    start_col,sign_natural,d0_col,d0_col,sign_natural _ (L.startAt h g),start_col,sign_twice,
    sign_twice,←map_add,L.move_contract]
  rfl

lemma start_grade (g : G) (a : z ∈ graded (shape G) (ht h l) n) :
    L.startAt h g z ∈ graded (shape G) (ht h l) (n+1) := by
  apply column_mem
  rintro ⟨i,j⟩ v
  obtain ⟨e,u⟩ := degree_entry a _ v
  dsimp only [ht] at e u
  rw [←col_single,start_col]
  have t := col_grade h i (L.move_degree g
    (single_degree (shape G) l (i:=j) (n:=n-h i) (by omega) u))
  rw [show h i+(n-h i+1)=n+1 by omega] at t
  exact sign_mem _ t

lemma start_old (g : G) (e : z ∈ low (Normal G) (old h) m) :
    L.startAt h g z ∈ low (Normal G) (old h) m := by
  apply column_mem
  rintro ⟨i,j⟩ w
  rw [←col_single,start_col]
  exact sign_mem _ (col_old (show h i<m from low_iff.mp e _ w) _)

def basedAt (h : I → ℕ) (x : Col (I × J) G) := color (anchor (d0 h Y) x) (L.startAt h)

theorem mixed (h : I → ℕ) (z : Col (I × J) G) :
    d0 h Y (L.basedAt h z z) + L.basedAt h z (d0 h Y z) = z :=
  local_identity _ _ (L.start_identity h) _

lemma based_grade (x : Col (I × J) G) (e : z ∈ graded (shape G) (ht h l) n) :
    L.basedAt h x z ∈ graded (shape G) (ht h l) (n+1) :=
  color_map _ _ (fun _ t g => L.start_grade g (pin_grade e t))

lemma based_old (x : Col (I × J) G) (e : z ∈ low (Normal G) (old h) m) :
    L.basedAt h x z ∈ low (Normal G) (old h) m :=
  color_map _ _ (fun _ t g => L.start_old g (pin_low e t))

end Acyclic
end HaefligerThurston.Wall.Tuples.Bridge
