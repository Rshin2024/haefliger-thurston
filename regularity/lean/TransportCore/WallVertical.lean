import TransportCore.WallFlat

/-! A split projection on coefficients induces split data on the
vertical columns, with the shift carried on the homotopy as well. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open FiniteOrderTools.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}


namespace Split
variable {φ : Map L M} (b : Split φ)

def sectionOp : (I →₀ R) →+ (I →₀ A) := diag fun _ => b.lift
def vertical (h : I → ℕ) := diag fun i => (sign A (h i)).comp b.H

lemma section_coeff (z : I →₀ R) (i : I) : b.sectionOp z i = b.lift (z i) :=
  diag_coeff _ _ _

lemma vertical_coeff (h : I → ℕ) (z : I →₀ A) (i : I) :
    b.vertical h z i = sign A (h i) (b.H (z i)) := diag_coeff _ _ _

lemma section_graded {z : I →₀ R} (u : z ∈ graded M h n) :
    b.sectionOp z ∈ graded L h n :=
  diag_graded (fun _ _ _ p => b.deg p) u

lemma section_low {z : I →₀ R} (u : z ∈ low R h r) : b.sectionOp z ∈ low A h r :=
  diag_low _ u

lemma section_send (z : I →₀ R) : φ.send (b.sectionOp z) = z := by
  ext
  rw [Map.send_coeff,section_coeff,section_eq]

lemma vertical_graded (u : z ∈ graded L h n) : b.vertical h z ∈ graded L h (n+1) := by
  intro i
  rw [vertical_coeff]
  by_cases e : z i = 0
  · rw [e,map_zero,map_zero];exact AddSubgroup.zero_mem _
  · obtain ⟨g,v⟩ := degree_entry u i (mem_support_iff.mpr e)
    rw [part,ite_eq_left (by omega),show n+1-h i=n-h i+1 by omega]
    exact sign_mem _ (b.rise v)

lemma vertical_low (u : z ∈ low A h r) : b.vertical h z ∈ low A h r := diag_low _ u

lemma vertical_send (h : I → ℕ) (z : I →₀ A) : φ.send (b.vertical h z) = 0 := by
  ext i
  rw [Map.send_coeff,vertical_coeff,zero_apply]
  exact (sign_natural _ φ.f.toAddMonoidHom _).trans
    (by change sign R (h i) (φ.f (b.H (z i))) = 0;rw [b.projected,map_zero])

lemma vertical_contract (h : I → ℕ) (e : φ.send z = 0) :
    primary D h (b.vertical h z) + b.vertical h (primary D h z) = z := by
  ext i
  have he : φ.f (z i) = 0 := by rw [←Map.send_coeff,e,zero_apply]
  rw [add_apply,p_coeff,vertical_coeff,vertical_coeff,p_coeff,
    sign_natural _ D.d,sign_natural _ b.H,sign_twice,sign_twice]
  exact b.filler _ he

end Split
end FiniteOrderTools.Wall
