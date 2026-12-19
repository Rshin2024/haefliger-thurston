import FiniteSlotColumns

/-!
# Finite sets of labels closed under taking all faces

For one input degree there are finitely many possible vertex functions
in each target degree. Chains in any of the resulting spans have
coordinates in a common finite free coefficient group.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set
open FreeAbelianGroup

structure Faces (M : Model) where
  label : ∀ n, Set (M.obj n)
  finite : ∀ n, (label n).Finite
  pull : ∀ {n m} {x : M.obj n}, x ∈ label n → ∀ f : Fin (m+1) → Fin (n+1), M.pull x f ∈ label m

variable {M : Model} {A : Action M} {n m : ℕ} {F : Set (M.obj n)} {z : M.A}

namespace Faces

def generated (h : F.Finite) : Faces M where
  label m := Set.range (fun u : F × (Fin (m+1) → Fin (n+1)) => M.pull u.1.val u.2)
  finite _ := by
    have : Finite F := h.to_subtype
    exact finite_range _
  pull := by
    rintro k l x ⟨⟨v,f⟩,rfl⟩ g
    exact ⟨(v,f ∘ g),(M.comp v.val f g).symm⟩

lemma contains (h : F.Finite) {x : M.obj n} (hx : x ∈ F) :
    x ∈ (generated h).label n := ⟨(⟨x,hx⟩,id),M.identity x⟩

variable (F : Faces M)

def space (n : ℕ) := span M n (· ∈ F.label n)

lemma gen_space {x : M.obj n} (h : x ∈ F.label n) : gen x ∈ F.space n :=
  span_gen (P:=fun x => x ∈ F.label n) h

lemma block {z : M.A} (h : z ∈ F.space n) : z ∈ M.block n := span_le _ h

lemma down {z : M.A} (h : z ∈ F.space (n+1)) : M.d z ∈ F.space n := by
  apply map_of_span _ h
  rintro _ ⟨x,hx,rfl⟩
  rw [d_succ]
  exact AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.zsmul_mem _
    (F.gen_space (F.pull hx i.succAbove)) _)

abbrev basis (n : ℕ) := ↥(F.label n)

instance (n : ℕ) : Finite (F.basis n) := (F.finite n).to_subtype

def includeAt (n : ℕ) : Col (F.basis n) M := lift (fun x => gen x.val)

open scoped Classical in
def record (n : ℕ) : M.A →+ FreeAbelianGroup (F.basis n) :=
  byDegree (M:=M) (n:=n) fun x => if h : x ∈ F.label n then of ⟨x,h⟩ else 0

lemma include_space (w : FreeAbelianGroup (F.basis n)) : F.includeAt n w ∈ F.space n := by
  apply on_columns
  intro x
  rw [includeAt,lift_apply_of]
  exact F.gen_space x.property

lemma include_record (h : z ∈ F.space n) : F.includeAt n (F.record n z) = z := by
  classical
  apply eq_of_span (f:=(F.includeAt n).comp (F.record n)) (g:=AddMonoidHom.id _) _ h
  rintro _ ⟨x,hx,rfl⟩
  rw [AddMonoidHom.comp_apply,record,byDegree_gen,dite_eq_left hx,includeAt,lift_apply_of,
    AddMonoidHom.id_apply]

end Faces
end HaefligerThurston.FiniteSlot
