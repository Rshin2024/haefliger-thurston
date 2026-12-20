import SheetCone

/-! The horizontal primitives preserve all stages. On a prescribed
window it suffices to have the splitting law there. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Wall Paths Cut Refinement Refinement.Tuples Finsupp
variable {I B A M : Type} [Ring A] [AddCommGroup M] {D : DGA A}
    {L : Shape D} {h : I → ℕ} {n k m c : ℕ}
    {W : Left L M} {X : Matrix L h} {lev : I → ℕ}
    {v : Col B I M} {l : List B} {i : I}

lemma horiz_far (e : v ∈ far M (level lev) n) :
    horizontal B I M v ∈ far M (level lev) n := by
  apply over_image e
  rintro ⟨l,i⟩ a z
  rw [horiz_one]
  apply face_mem
  intro t _
  rw [line_one]
  apply over_one
  exact a

lemma vertical_far (W : Left L M) (a : Nearby X lev c)
    (e : v ∈ far M (level lev) (n+c)) : vertical W X B v ∈ far M (level lev) n :=
  AddSubgroup.sub_mem _ (far_step _ W (row_nearby _ a) e)
    (far_mono (Nat.le_add_right ..) (horiz_far e))

namespace Slice
variable [Fintype B] (T : Slice B I M)

lemma stays (e : v ∈ far M (level lev) n) : T.cone v ∈ far M (level lev) n := by
  apply over_image e
  rintro ⟨l,i⟩ a z
  rw [cone_one]
  apply sum_mem
  intro b _
  apply over_one
  exact a

def Splits (lev : I → ℕ) (n : ℕ) (v : Col B I M) :=
  ∀ p∈v.support, level lev p < n → ∑ b, T p.2 b (v p) = v p

lemma correction (e : T.Splits lev n v) :
    horizontal B I M (T.cone v) + T.cone (horizontal B I M v) - v ∈ far M (level lev) n := by
  refine each_mem (v:=v) ((horizontal B I M).comp T.cone +
    T.cone.comp (horizontal B I M) - AddMonoidHom.id _) ?_
  rintro ⟨l,i⟩ a
  rw [AddMonoidHom.sub_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,AddMonoidHom.id_apply,T.leading]
  by_cases b : level lev (l,i) < n
  · rw [e (l,i) a b,sub_self]
    exact AddSubgroup.zero_mem _
  · rw [←single_sub]
    apply over_one
    exact Nat.le_of_not_lt b

lemma exact_on (e : T.Splits lev n v) (w : horizontal B I M v ∈ far M (level lev) n) :
    horizontal B I M (T.cone v) - v ∈ far M (level lev) n := by
  convert AddSubgroup.sub_mem _ (T.correction e) (T.stays w) using 1
  abel

end Slice
end HaefligerThurston.Sheets
