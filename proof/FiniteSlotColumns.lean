import FiniteSlotMarks

/-!
# Finite free spectators and arbitrary integral observation equations

Columns are specified by an additive map from the free group on their
index type. Every subgroup of this coefficient group can impose zero
rows after one chosen observation.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set
open ThinArray.Slit (pairs)
open FreeAbelianGroup

abbrev Col (W : Type) (M : Model) := FreeAbelianGroup W →+ M.A

variable {M N : Model} {W J : Type} {A : Action M} {n m : ℕ}

def applyTo (f : M.A →+ N.A) : Col W M →+ Col W N := AddMonoidHom.compHom f

def allIn (W : Type) (D : AddSubgroup M.A) : AddSubgroup (Col W M) where
  carrier := {z | ∀ w, z w ∈ D}
  zero_mem' _ := D.zero_mem
  add_mem' h k w := D.add_mem (h w) (k w)
  neg_mem' h w := D.neg_mem (h w)

def testAt (Q : AddSubgroup (FreeAbelianGroup W)) (D : AddSubgroup M.A) :
    AddSubgroup (Col W M) where
  carrier := {z | ∀ w ∈ Q, z w ∈ D}
  zero_mem' _ _ := D.zero_mem
  add_mem' h k w e := D.add_mem (h w e) (k w e)
  neg_mem' h w e := D.neg_mem (h w e)

lemma on_columns {z : Col W M} {D : AddSubgroup M.A} (h : ∀ w, z (of w) ∈ D)
    (v : FreeAbelianGroup W) : z v ∈ D := by
  induction v using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero];exact D.zero_mem
  | neg _ ih => rw [map_neg];exact D.neg_mem ih
  | add _ _ ih ik => rw [map_add];exact D.add_mem ih ik
  | of w => exact h w

lemma finite_columns [Finite W] {z : Col W M} (h : ∀ w, z w ∈ M.block n) :
    ∃ F : Set (M.obj n), F.Finite ∧ ∀ w, z w ∈ span M n (· ∈ F) := by
  choose G hg e using fun i => block_finite (h (of i))
  exact ⟨_,finite_iUnion hg,on_columns fun i => span_mono (fun _ h => mem_iUnion.mpr ⟨i,h⟩)
    (e i)⟩

def columns (W : Type) (M : Model) : Assembly.Complex (Col W M) where
  chain n := allIn W (M.grade n)
  d := applyTo M.d
  down _ _ h w := d_grade (h w)
  sq _ _ _ := AddMonoidHom.ext (fun _ => d_sq _ _)

structure Equations (A : Action M) (J : Type) where
  compact : Test A
  sheet : J → Test A

namespace Equations

variable (Q : Equations A J) (H : J → AddSubgroup (FreeAbelianGroup W))

def fit (n : ℕ) : AddSubgroup (Col W M) :=
  allIn W (Q.compact.ker n) ⊓ ⨅ j, testAt (H j) ((Q.sheet j).ker n)

lemma mem {z : Col W M} :
    z ∈ Q.fit H n ↔ (∀ w, z w ∈ Q.compact.ker n) ∧ ∀ j, ∀ w ∈ H j, z w ∈ (Q.sheet j).ker n :=
  ⟨fun h => ⟨h.1,fun j => AddSubgroup.mem_iInf.mp h.2 j⟩,
    fun h => ⟨h.1,AddSubgroup.mem_iInf.mpr h.2⟩⟩

lemma down {z : Col W M} (h : z ∈ Q.fit H (n+1)) : M.d.comp z ∈ Q.fit H n := by
  obtain ⟨a,b⟩ := (Q.mem H).mp h
  exact (Q.mem H).mpr ⟨fun w => Q.compact.ker_d (a w),fun j w e => (Q.sheet j).ker_d (b j w e)⟩

def domain : Assembly.Domain (columns W M) where
  fit := Q.fit H
  small _ _ h w := Q.compact.ker_grade (h.1 w)
  down _ _ h := Q.down H h

def Fills (n : ℕ) := ∀ (W : Type) [Finite W] (H : J → AddSubgroup (FreeAbelianGroup W)),
  Subsingleton ((Q.domain H).C.H n)

lemma fill (h : Q.Fills n) [Finite W] {z : Col W M}
    (hz : z ∈ Q.fit H n) (hd : M.d.comp z = 0) :
    ∃ v ∈ Q.fit H (n+1), M.d.comp v = z := (Q.domain H).C.fill n (h W H) hz hd

end Equations
end HaefligerThurston.FiniteSlot
