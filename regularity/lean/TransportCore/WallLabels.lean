import TransportCore.WallBar
import TransportCore.WallLinear

/-! Admissible slots at a single frequency. The height cutoff can be
restored by extracting the requested homogeneous part at the end. -/
noncomputable section
namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {F G I : Type} [Monoid F] [Monoid G] {h : I → ℕ}

variable {P : Price} {k j n r p : ℕ}

open Finsupp FiniteOrderTools.Refinement
namespace Cluster
variable {Q : Menu P} {C : Cluster G} {v : Bar (Label G) (Normal G)} {m : ℕ}


def listOK (C : Cluster G) (Q : Menu P) (k : ℕ) (l : List (Label G)) :=
  ∀ i ∈ l, C.point Q k (simplex i.val)

lemma list_raise {l : List (Label G)} (t : k ≤ j) (a : C.listOK Q k l) :
    C.listOK Q j l := fun i h => C.point_weaken Q t (a i h)

lemma list_cons {i : Label G} {l : List (Label G)} :
    C.listOK Q k (i::l) ↔ C.point Q k (simplex i.val) ∧ C.listOK Q k l := by
  simp [listOK]

def slots (C : Cluster G) (Q : Menu P) (p : ℕ) : Labels (grading G).height p where
  ok k l := (grading G).height l ≤ p ∧ C.listOK Q k l
  weaken e a := ⟨a.1,list_raise e a.2⟩
  height a := a.1

def loose (C : Cluster G) (Q : Menu P) (k : ℕ) (v : Bar (Label G) (Normal G)) :=
  ∃ l a, C.listOK Q k l ∧ C.point Q k a ∧ v = single l a

lemma restrict (a : Terms (C.loose Q k) m v) (g : v ∈ graded (shape G) (grading G).height n)
    (t : n ≤ p) : Terms ((C.pool Q).cell (C.slots Q p) k) m v := by
  rw [←slicer_id g,←Nat.mul_one m]
  apply a.map
  rintro y ⟨l,x,u,w,rfl⟩
  obtain ⟨S,j,r,b,s,e,f,rfl⟩ := w
  rw [slicer,diag_single,slice_simplex]
  split
  · rename_i h'
    exact Terms.single ⟨l,_,⟨by omega,u⟩,⟨S,j,r,b,s,e,f,rfl⟩,rfl⟩
  · rw [single_zero];exact Terms.empty

lemma loose_raise (t : k ≤ j) (a : Terms (C.loose Q k) m v) : Terms (C.loose Q j) m v := by
  apply a.relax
  rintro _ ⟨l,x,u,w,rfl⟩
  exact ⟨l,x,list_raise t u,C.point_weaken Q t w,rfl⟩

lemma loose_prefix {i : Label G} (h : C.point Q k (simplex i.val))
    (a : Terms (C.loose Q k) m v) : Terms (C.loose Q k) m (prefixSlot i v) := by
  apply a.change
  rintro _ ⟨l,x,u,w,rfl⟩
  exact ⟨_,_,list_cons.mpr ⟨h,u⟩,w,prefix_one ..⟩

end Cluster
end FiniteOrderTools.Wall.Tuples
