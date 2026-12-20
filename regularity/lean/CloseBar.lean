import AnyPrimitive
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! Local integral bar chains with mathlib's unnormalized differentials.
Fillings may use only triples obeying the prescribed C¹ bound. -/
noncomputable section
namespace HaefligerThurston.CloseBar
open Rapid Filter Metric Set Finsupp groupHomology
open HaefligerThurston.Local.Integral (trivialRep)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (ε : ℝ)
  {x y z : Diff E}

abbrev Two (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (Diff E × Diff E) →₀ ℤ
abbrev Three (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (Diff E × Diff E × Diff E) →₀ ℤ

def triples (ε : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :=
  {p : Diff E × Diff E × Diff E |
    Rapid.gauge p.1 1 ≤ ε ∧ Rapid.gauge p.2.1 1 ≤ ε ∧ Rapid.gauge p.2.2 1 ≤ ε}

def boundary (ε : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    Submodule ℤ (Two E) :=
  (Finsupp.supported ℤ ℤ (triples ε E)).map (d₃₂ (trivialRep (Diff E))).hom

abbrev Coeff (ε : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :=
  Two E ⧸ boundary ε E

def q (ε : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    Two E →ₗ[ℤ] Coeff ε E := (boundary ε E).mkQ

def face (x y : Diff E) := q ε E (single (x,y) 1)

lemma tetra (hx : Rapid.gauge x 1 ≤ ε) (hy : Rapid.gauge y 1 ≤ ε)
    (hz : Rapid.gauge z 1 ≤ ε) :
    face ε x y + face ε (x*y) z = face ε y z + face ε x (y*z) := by
  have h : d₃₂ (trivialRep (Diff E)) (single (x,y,z) (1:ℤ)) ∈ boundary ε E :=
    ⟨_,Finsupp.single_mem_supported ℤ (1:ℤ) (show (x,y,z) ∈ triples ε E from ⟨hx,hy,hz⟩),rfl⟩
  have e := (Submodule.Quotient.mk_eq_zero (boundary ε E)).mpr h
  change q ε E (d₃₂ (trivialRep (Diff E)) (single (x,y,z) (1:ℤ))) = 0 at e
  rw [d₃₂_single,Rep.trivial_ρ_apply] at e
  change q ε E (single (y,z) 1 - single (x*y,z) 1 + single (x,y*z) 1 - single (x,y) 1) = 0 at e
  rw [map_sub,map_add,map_sub,sub_eq_zero] at e
  unfold face
  rw [←e]
  abel

open scoped Classical in
def defect (x y : Diff E) :=
  if x = 1 ∨ y = 1 then 0 else face ε x y - face ε (1:Diff E) 1

lemma honest (hp : 0 < ε) (hx : Rapid.gauge x 1 ≤ ε) (hy : Rapid.gauge y 1 ≤ ε) :
    defect ε x y = face ε x y - face ε (1:Diff E) 1 := by
  have h₀ : Rapid.gauge (1:Diff E) 1 ≤ ε := (gauge_one _).trans_le hp.le
  unfold defect
  split
  · rename_i eq
    rcases eq with rfl|rfl
    · have h := tetra ε h₀ h₀ hy
      rw [one_mul,one_mul,add_comm (face ε 1 1)] at h
      exact (sub_eq_zero.mpr (add_left_cancel h).symm).symm
    · have h := tetra ε hx h₀ h₀
      rw [one_mul,mul_one] at h
      exact (sub_eq_zero.mpr (add_right_cancel h)).symm
  · rfl

end HaefligerThurston.CloseBar
