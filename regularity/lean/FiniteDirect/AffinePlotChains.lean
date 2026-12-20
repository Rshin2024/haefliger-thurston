import FiniteDirect.AffinePlotBar
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Integral unnormalized chains of actual plots through dimension three

The boundary is alternating deletion in barycentric coordinates.
All finite chains, including repeated vertices, are allowed.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot
open Rapid Finsupp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

abbrev Chain (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  Plot E n →₀ ℤ

def atom (σ : Plot E n) : Chain E n := single σ 1

lemma on_support {X M : Type} [AddCommGroup M]
    (f g : (X →₀ ℤ) →ₗ[ℤ] M) (v : X →₀ ℤ)
    (h : ∀ x ∈ v.support, f (single x 1) = g (single x 1)) : f v = g v := by
  have he : v = ∑ i ∈ v.support, v i • single i (1:ℤ) := by
    simp only [smul_single,smul_eq_mul,mul_one]
    exact v.sum_single.symm
  rw [he,map_sum,map_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [map_zsmul,map_zsmul,h x hx]

def d₂ : Chain E 2 →ₗ[ℤ] Chain E 1 :=
  linearCombination ℤ (fun σ => atom (σ.face 0) - atom (σ.face 1) + atom (σ.face 2))

def d₃ : Chain E 3 →ₗ[ℤ] Chain E 2 :=
  linearCombination ℤ (fun σ => atom (σ.face 0) - atom (σ.face 1) +
    atom (σ.face 2) - atom (σ.face 3))

lemma d₂_atom (σ : Plot E 2) : d₂ (atom σ) =
    atom (σ.face 0) - atom (σ.face 1) + atom (σ.face 2) := by
  rw [d₂,atom,linearCombination_single,one_smul]

lemma d₃_atom (σ : Plot E 3) : d₃ (atom σ) =
    atom (σ.face 0) - atom (σ.face 1) + atom (σ.face 2) - atom (σ.face 3) := by
  rw [d₃,atom,linearCombination_single,one_smul]

def edge (σ : Plot E n) (a b : Point n) : Chain E 1 := atom (σ.pull ![a,b])
def triangle (σ : Plot E n) (a b c : Point n) : Chain E 2 := atom (σ.pull ![a,b,c])
def tetra (σ : Plot E n) (a b c d : Point n) : Chain E 3 := atom (σ.pull ![a,b,c,d])

lemma faces_triangle (σ : Plot E n) (a b c : Point n) :
    (σ.pull ![a,b,c]).face 0 = σ.pull ![b,c] ∧
    (σ.pull ![a,b,c]).face 1 = σ.pull ![a,c] ∧
    (σ.pull ![a,b,c]).face 2 = σ.pull ![a,b] := by
  simp only [Plot.face_pull]
  refine ⟨?_,?_,?_⟩ <;> apply congrArg σ.pull <;> funext j <;> fin_cases j <;> rfl

lemma faces_tetra (σ : Plot E n) (a b c d : Point n) :
    (σ.pull ![a,b,c,d]).face 0 = σ.pull ![b,c,d] ∧
    (σ.pull ![a,b,c,d]).face 1 = σ.pull ![a,c,d] ∧
    (σ.pull ![a,b,c,d]).face 2 = σ.pull ![a,b,d] ∧
    (σ.pull ![a,b,c,d]).face 3 = σ.pull ![a,b,c] := by
  simp only [Plot.face_pull]
  refine ⟨?_,?_,?_,?_⟩ <;> apply congrArg σ.pull <;> funext j <;> fin_cases j <;> rfl

lemma d_triangle (σ : Plot E n) (a b c : Point n) :
    d₂ (triangle σ a b c) = edge σ b c - edge σ a c + edge σ a b := by
  obtain ⟨ha,hb,hc⟩ := faces_triangle σ a b c
  rw [triangle,d₂_atom,ha,hb,hc]
  rfl

lemma d_tetra (σ : Plot E n) (a b c d : Point n) :
    d₃ (tetra σ a b c d) = triangle σ b c d - triangle σ a c d +
      triangle σ a b d - triangle σ a b c := by
  obtain ⟨ha,hb,hc,hd⟩ := faces_tetra σ a b c d
  rw [tetra,d₃_atom,ha,hb,hc,hd]
  rfl

lemma pull1 (σ : Plot E 1) : σ.pull ![corner 0,corner 1] = σ := by
  have h : ![corner 0,corner 1] = (corner : Fin 2 → Point 1) := by
    funext j; fin_cases j <;> rfl
  rw [h,Plot.pull_identity]

lemma pull2 (σ : Plot E 2) : σ.pull ![corner 0,corner 1,corner 2] = σ := by
  have h : ![corner 0,corner 1,corner 2] = (corner : Fin 3 → Point 2) := by
    funext j; fin_cases j <;> rfl
  rw [h,Plot.pull_identity]

lemma pull3 (σ : Plot E 3) : σ.pull ![corner 0,corner 1,corner 2,corner 3] = σ := by
  have h : ![corner 0,corner 1,corner 2,corner 3] = (corner : Fin 4 → Point 3) := by
    funext j; fin_cases j <;> rfl
  rw [h,Plot.pull_identity]

lemma d₂_d₃_atom (σ : Plot E 3) : d₂ (d₃ (atom σ)) = 0 := by
  have he : atom σ = tetra σ (corner 0) (corner 1) (corner 2) (corner 3) := by
    rw [tetra,pull3]
  rw [he,d_tetra,map_sub,map_add,map_sub]
  simp only [d_triangle]
  abel

lemma d₂_d₃ (v : Chain E 3) : d₂ (d₃ v) = 0 :=
  on_support (d₂.comp d₃) 0 v (fun σ _ => d₂_d₃_atom σ)

end FiniteOrderTools.AffinePlot
