import TransportCore.WallLift

/-! Extending coefficients and comparing projected columns. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open FiniteOrderTools.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}


lemma finite_depth (h : I → ℕ) (z : I →₀ A) : ∃ r, z ∈ low A h r := by
  obtain ⟨t,ht⟩ := (z.support.image h).exists_le
  exact ⟨t+1,low_iff.mpr fun i e => Nat.lt_succ_of_le (ht _ (Finset.mem_image_of_mem h e))⟩

namespace Matrix
variable (X : Matrix L h) (Y : Matrix M h)
def d := total D h X.row

lemma flat_all (r : ℕ) : Flat D h X.row r := fun i _ => X.flat i

lemma square (z : I →₀ A) : X.d (X.d z) = 0 := by
  obtain ⟨r,hr⟩ := finite_depth h z
  exact total_sq X.small X.homogeneous (X.flat_all r) hr

lemma grade (a : z ∈ graded L h n) : X.d z ∈ graded L h (n-1) :=
  total_graded X.small X.homogeneous a

variable (φ : Map L M)
def Port := ∀ i, φ.send (X.row i) = Y.row i

lemma passes (p : X.Port Y φ) (z : I →₀ A) :
    φ.send (X.d z) = Y.d (φ.send z) := by
  obtain ⟨r,hr⟩ := finite_depth h z
  exact φ.send_total (g':=Y.row) (fun i _ => p i) hr

def change : Matrix M h where
  row i := φ.send (X.row i)
  small i := φ.send_low (X.small i)
  homogeneous i := φ.send_graded (X.homogeneous i)
  flat i := by
    have e := φ.send_total (g':=fun j => φ.send (X.row j))
      (fun j _ => rfl) (X.small i)
    exact e.symm.trans (by rw [X.flat,map_zero])

lemma changed : X.Port (X.change φ) φ := fun _ => rfl

def Reduced (D : DGA A) (h : I → ℕ) (z : I →₀ A) : Prop := ∀ i, h i = 0 → D.e (z i) = 0

lemma projected (z : I →₀ A) : Reduced C h (φ.send z) ↔ Reduced D h z := by
  simp only [Reduced,Map.send_coeff,φ.eps]

structure Filler (X : Matrix L h) where
  value : ℕ → (I →₀ A) →+ (I →₀ A)
  fits : ∀ n, ∀ z ∈ graded L h n, value n z ∈ graded L h (n+1)
  fills : ∀ n, ∀ z ∈ graded L h n, X.d z = 0 → Reduced D h z → X.d (value n z) = z

end Matrix
end FiniteOrderTools.Wall
