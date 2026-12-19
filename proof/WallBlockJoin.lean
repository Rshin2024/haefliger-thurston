import WallBlockLeaf

/-! Merging resolutions indexed by the two sides of a partition.
The coordinates can have different group types. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {ι : Type} {Z : ι → Type} [∀ i, Monoid (Z i)] {k r p q n : ℕ}

namespace Block
open Test

abbrev part (Z : ι → Type) (P : ι → Prop) (i : Subtype P) := Z i.val
abbrev other (P : ι → Prop) (i : ι) := ¬P i

variable {P : ι → Prop} [DecidablePred P]
    (X : Block (part Z P)) (Y : Block (part Z (other P)))


def joinCoord (i : ι) : X.space × Y.space →* Z i :=
  if a : P i then (X.coord ⟨i,a⟩).comp (MonoidHom.fst _ _)
  else (Y.coord ⟨i,a⟩).comp (MonoidHom.snd _ _)

lemma yes (x : X.space × Y.space) (i : Subtype P) :
    joinCoord X Y i.val x = X.coord i x.1 := by
  rw [joinCoord,dite_eq_left i.property];rfl

lemma no (x : X.space × Y.space) (i : Subtype (other P)) :
    joinCoord X Y i.val x = Y.coord i x.2 := by
  rw [joinCoord,dite_eq_right i.property];rfl

lemma bijection : Function.Bijective (fun x i => joinCoord X Y i x) := by
  constructor
  · intro a b e
    apply Prod.ext
    · apply X.bij.1
      funext i
      exact (yes X Y a i).symm.trans ((congrFun e i.val).trans (yes X Y b i))
    · apply Y.bij.1
      funext i
      exact (no X Y a i).symm.trans ((congrFun e i.val).trans (no X Y b i))
  · intro f
    obtain ⟨x,hx⟩ := X.bij.2 (fun i => f i.val)
    obtain ⟨y,hy⟩ := Y.bij.2 (fun i => f i.val)
    refine ⟨(x,y),?_⟩
    funext i
    by_cases e : P i
    · exact (yes X Y (x,y) ⟨i,e⟩).trans (congrFun hx ⟨i,e⟩)
    · exact (no X Y (x,y) ⟨i,e⟩).trans (congrFun hy ⟨i,e⟩)

def unionAxes (x : X.index) (y : Y.index) : Finset ι := by
  classical
  exact (X.axes x).map (Function.Embedding.subtype P) ∪
    (Y.axes y).map (Function.Embedding.subtype (other P))

omit [DecidablePred P] in
lemma union_bound (x : X.index) (y : Y.index) :
    (unionAxes X Y x y).card ≤ X.size x + Y.size y := by
  classical
  rw [unionAxes]
  apply le_trans (Finset.card_union_le _ _)
  rw [Finset.card_map,Finset.card_map]
  exact Nat.add_le_add (X.rank x) (Y.rank y)

def combine : Block Z where
  space := X.space × Y.space
  index := X.index × Y.index
  size := ht X.size Y.size
  mat := matrix X.mat Y.mat
  base := mark X.base Y.base
  con := contraction X.con Y.con
  coord := joinCoord X Y
  bij := bijection X Y
  axes a := unionAxes X Y a.1 a.2
  rank a := union_bound X Y a.1 a.2
  test C := (X.test (fun i => C i.val)).joint (Y.test (fun i => C i.val))

end Block
end HaefligerThurston.Wall.Tuples
