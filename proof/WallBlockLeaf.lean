import WallBlock

/-! One leaf and the guarantee that every occupied frequency actually
occurs in a vertex of a nonzero slot. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {ι : Type} {Z : ι → Type} [∀ i, Monoid (Z i)] {k r p q n : ℕ}

namespace Block
open Test

lemma active_value {G : Type} [Monoid G] (i : Label G) :
    ∃ x ∈ i.val, x ≠ 1 := by
  obtain ⟨l,h,d,u⟩ := i
  change ∃ x ∈ l, x ≠ 1
  by_contra! e
  cases l with
  | nil => exact h rfl
  | cons a l =>
    have f := e a (List.mem_cons_self ..)
    cases l with
    | nil => exact u (by rw [f])
    | cons b l =>
      have g := e b (by simp)
      apply d
      rw [f,g]
      exact .repeated ..

variable [Subsingleton ι] (Z : ι → Type) [∀ i, Monoid (Z i)] (i : ι)

def sendOne (j : ι) : Z i →* Z j :=
  Subsingleton.elim i j ▸ (MonoidHom.id (Z i))

lemma send_self (x : Z i) : sendOne Z i i x = x := rfl

def single : Block Z where
  space := Z i
  index := List (Label (Z i))
  size := (grading (Z i)).height
  mat := bar (Z i)
  base := barMark (Z i)
  con := barContract (Z i)
  coord := sendOne Z i
  bij := by
    constructor
    · exact fun _ _ e => congrFun e i
    · intro f
      refine ⟨f i,?_⟩
      funext j
      rw [Subsingleton.elim j i]
      exact send_self _ _ _
  axes l := match l with
    | [] => ∅
    | _::_ => {i}
  rank l := by
    cases l with
    | nil => simp
    | cons _ _ => rw [Finset.card_singleton,Grading.height_cons];omega
  test C := singleTest (C i)

theorem valid_single (n : ℕ) : (single Z i).Valid n where
  read C k U h j := by
    rw [Subsingleton.elim j i]
    exact ⟨U,h,fun _ w => w⟩
  write C k U h := by
    obtain ⟨V,v,u⟩ := h i
    exact ⟨V,v,fun _ a => u _ a⟩
  uses C k l a j e := by
    rw [Subsingleton.elim j i]
    change List (Label (Z i)) at l
    cases l with
    | nil => exact False.elim (Finset.notMem_empty _ e)
    | cons z l =>
      obtain ⟨V,b,w⟩ := a z (List.mem_cons_self ..)
      obtain ⟨x,y,c⟩ := active_value z
      exact ⟨V,b,x,w x y,c⟩
  rename C D k r l a e := by
    intro z hz
    have t : i ∈ (single Z i).axes l := by
      change List (Label (Z i)) at l
      cases l <;> first | contradiction | exact Finset.mem_singleton_self _
    obtain ⟨V,b,w⟩ := a z hz
    obtain ⟨W,c,u⟩ := e i t V b
    exact ⟨W,c,fun x h => u (w x h)⟩
  rooted C := rooted_leaf _
  rows C := rows_leaf _
  bounded C p := adjust_rate (bounded_leaf _ p) (Nat.zero_le _) (width_pos p n)

end Block
end HaefligerThurston.Wall.Tuples
