import PairedMatched

/-! A finite graph of normalized vertices. A class containing
one always uses one as its representative. -/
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


structure Net (G : Type) [Group G] where
  points : Finset G
  unit : 1 ∈ points
  pairs : G → G → Prop
  ends : ∀ {a b}, pairs a b → a ∈ points ∧ b ∈ points

namespace Net
variable (U : Net G)

def choose (g : G) := if Walk.same U.pairs g 1 then 1 else Walk.representative U.pairs g

lemma pathTo (g : G) : Walk.same U.pairs g (U.choose g) := by
  rw [choose]
  split
  · assumption
  · exact Walk.nearby _ _

lemma same (e : Walk.same U.pairs a b) : U.choose a = U.choose b := by
  have w : Walk.same U.pairs a 1 ↔ Walk.same U.pairs b 1 :=
    ⟨Walk.same_trans (Walk.same_symm e),Walk.same_trans e⟩
  exact if_congr w rfl (Walk.constant e)

def rounding : Rounding G where
  f := U.choose
  one := ite_eq_left (Walk.same_refl _ _)
  idem g := (U.same (U.pathTo g)).symm

lemma inside (a : G) (h : a ∈ U.points) : U.choose a ∈ U.points := by
  have s {u v : G} (b : u ∈ U.points) (c : Walk.same U.pairs u v) : v ∈ U.points := by
    obtain ⟨n,e⟩ := c
    induction e with
    | nil => exact b
    | next f _ ih => exact ih (f.elim (fun u => (U.ends u).2) (fun u => (U.ends u).1))
  exact s h (U.pathTo a)

lemma distance (a : G) :
    ∃ n ≤ 2*U.points.card, Walk U.pairs a (U.choose a) n :=
  Walk.short (U.pathTo a) (fun _ _ e => (U.ends e).1)

def paint (T : Set I) : Palette I G where
  tag := T
  points := ↑U.points
  unit := U.unit
  P := U.rounding
  remains := U.inside

lemma belongs (T : Set I) (e : U.pairs a b) : (U.paint T).aligned a b :=
  ⟨(U.ends e).1,(U.ends e).2,U.same ⟨1,.next (.inl e) (.nil _)⟩⟩

lemma travel {V : Net G} (f : G → G) (q : ∀ a b, U.pairs a b → V.pairs (f a) (f b))
    (a : G) : V.choose (f a) = V.choose (f (U.choose a)) := by
  apply V.same
  obtain ⟨n,h⟩ := U.pathTo a
  generalize U.choose a = b at h ⊢
  refine ⟨n,?_⟩
  induction h with
  | nil => exact .nil _
  | next e _ ih => exact Walk.next (e.imp (q _ _) (q _ _)) ih

end Net
end HaefligerThurston.Wall.Tuples.Paired
