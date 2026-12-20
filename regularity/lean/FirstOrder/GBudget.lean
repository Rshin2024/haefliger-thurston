import FirstOrder.GTime
import TransportCore.PlaceComplexChain
import TransportCore.PathsPosDouble

/-! # Reduced array chains and the two time budgets

Reduction commutes with the ordinary alternating boundary. A finite
chain satisfying a size test gives a finite sum of admissible terms
in the corresponding time vertex or time edge.
-/
noncomputable section
namespace HTFirst.Time
open FiniteOrderTools FiniteOrderTools.Placement.Linear
open FiniteOrderTools.Refinement.Tuples

variable {n k p i : ℕ} {I : Type}

def clean (z : (obj n I).Ch k) : (X n I).A :=
  (X n I).clean ((X n I).insert k z)

theorem clean_d (z : (obj n I).Ch (k+1)) :
    (X n I).d (clean z) = clean ((obj n I).d k z) := by
  unfold clean
  erw [← Model.clean_d,← Model.insert_bd]
  rfl

theorem clean_sub (z w : (obj n I).Ch k) :
    clean (z - w) = clean z - clean w := by
  unfold clean
  erw [map_sub,map_sub]

@[simp] theorem clean_zero : clean (0 : (obj n I).Ch k) = 0 := by
  unfold clean
  erw [map_zero]

private theorem finite_terms {B : Type} [AddCommGroup B]
    (P : B → Prop) (F : (X n I).A →+ B) (z : (obj n I).Ch k)
    (hs : ∀ T ∈ z.support, P (F (Model.red (M := X n I) (n := k) T))) :
    ∃ D, Terms P D (F (clean z)) := by
  let U : AddSubgroup B := {
    carrier := {b | ∃ D, Terms P D b}
    zero_mem' := ⟨0,Terms.zero⟩
    add_mem' := by
      rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,ha.add hb⟩
    neg_mem' := by
      rintro _ ⟨a,ha⟩
      exact ⟨a,ha.neg⟩ }
  let L : (obj n I).Ch k →+ B :=
    F.comp ((X n I).clean.comp ((X n I).insert k).toAddMonoidHom)
  change L z ∈ U
  rw [Strip.Obj.expand z,map_sum]
  apply AddSubgroup.sum_mem
  intro T hT
  rw [map_zsmul]
  apply AddSubgroup.zsmul_mem
  change F ((X n I).clean ((X n I).insert k (Model.basis (M := X n I) (n := k) T))) ∈ U
  erw [Model.insert_basis,Model.clean_gen]
  exact ⟨1,Terms.single (hs T hT)⟩

theorem budget_V (z : (obj n I).Ch k) (hk : k ≤ p+1)
    (hs : ∀ T ∈ z.support, Size i T) :
    ∃ D, Terms (Item p i k) D (V i (clean z)) :=
  finite_terms _ _ z (fun T hT => ⟨hk,.inl ⟨T,hs T hT,rfl⟩⟩)

theorem budget_H (z : (obj n I).Ch k) (hk : k+1 ≤ p+1)
    (hs : ∀ T ∈ z.support, Size (i+1) T) :
    ∃ D, Terms (Item p i (k+1)) D (H i (clean z)) :=
  finite_terms _ _ z (fun T hT => ⟨hk,.inr ⟨k,rfl,T,hs T hT,rfl⟩⟩)

end HTFirst.Time
