import TransportCore.WallTransferBound

/-! Selecting terms of the right degree never increases width.
This allows the polynomial estimate to be linear on arbitrary signed lists. -/
noncomputable section
namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {F G I : Type} [Monoid F] [Monoid G] {h : I → ℕ}

variable {P : Price} {k j n r p : ℕ}

open Finsupp FiniteOrderTools.Refinement

def slice (G : Type) (i n : ℕ) : Normal G →+ Normal G :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift (fun l => if i+l.length=n+1 then simplex l else 0)) (by
      have a : degenerateChains G ≤ (FreeAbelianGroup.lift
          (fun l => if i+l.length=n+1 then simplex l else (0:Normal G))).ker := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨l,e,rfl⟩
        apply AddMonoidHom.mem_ker.mpr
        simp only [word,FreeAbelianGroup.lift_apply_of,simplex_degenerate e,ite_self]
      apply (AddSubgroup.closure_le _).mpr
      rintro w (rfl|h)
      · apply AddMonoidHom.mem_ker.mpr
        simp only [word,FreeAbelianGroup.lift_apply_of,simplex_nil,ite_self]
      · exact a h)

lemma slice_simplex (l : List G) (i n : ℕ) :
    slice G i n (simplex l) = if i+l.length=n+1 then simplex l else 0 :=
  FreeAbelianGroup.lift_apply_of _ _

lemma slice_id {a : Normal G} (e : k+j=n) (v : a ∈ level G j) :
    slice G k n a = a := by
  induction v using AddSubgroup.closure_induction with
  | zero => rw [map_zero]
  | neg _ _ ih => rw [map_neg,ih]
  | add _ _ _ _ ih ik => rw [map_add,ih,ik]
  | mem _ h =>
    obtain ⟨l,g,_,rfl⟩ := h
    rw [slice_simplex,ite_eq_left (by omega)]

def slicer (G : Type) [Monoid G] (h : I → ℕ) (n : ℕ) :=
  diag (A:=Normal G) (R:=Normal G) (fun i => slice G (h i) n)

lemma slicer_id {z : I →₀ Normal G} (a : z ∈ graded (shape G) h n) : slicer G h n z = z := by
  ext i
  rw [slicer,diag_coeff]
  by_cases e : z i = 0
  · rw [e,map_zero]
  · obtain ⟨l,b⟩ := degree_entry a i (mem_support_iff.mpr e)
    exact slice_id (Nat.add_sub_of_le l) b

namespace Cluster
variable {Q : Menu P} {B : Labels h p} {C : Cluster G} {z : I →₀ Normal G} {m : ℕ}

def items (Q : Menu P) (C : Cluster G) (B : Labels h p) (k n : ℕ) (a : I →₀ Normal G) :=
  (C.pool Q).cell B k a ∧ a ∈ graded (shape G) h n

theorem slice_terms (a : Terms ((C.pool Q).cell B k) m z)
    (b : z ∈ graded (shape G) h n) : Terms (items Q C B k n) m z := by
  rw [←slicer_id b,←Nat.mul_one m]
  apply a.map
  rintro y ⟨i,x,u,v,rfl⟩
  obtain ⟨S,j,g,t,l,f,w,rfl⟩ := v
  rw [slicer,diag_single,slice_simplex]
  split
  · exact Terms.single ⟨⟨i,_,u,⟨S,j,g,t,l,f,w,rfl⟩,rfl⟩,
      single_degree (shape G) h (show h i+j=n by omega) (simplex_grade f)⟩
  · rw [single_zero]; exact Terms.empty

end Cluster
end FiniteOrderTools.Wall.Tuples
