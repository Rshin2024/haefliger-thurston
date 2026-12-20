import FiniteDirect.AffinePlotContinuity

/-!
# Ordered midpoint subdivision with a controlled chain homotopy

Every new triangle has the order induced by its displayed tuple.
The central one has negative sign. Cone the difference, including
the three already specified edge prisms, inside the original domain.
The construction works in unnormalized chains, including degeneracies.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot
open Finsupp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

lemma triangle_pull (σ : Plot E n) (v : Fin 2 → Point n) (a b c : Point 1) :
    triangle (σ.pull v) a b c = triangle σ (bary v a) (bary v b) (bary v c) := by
  rw [triangle,triangle,Plot.pull_comp]
  apply congrArg (fun w => atom (σ.pull w))
  funext i
  fin_cases i <;> rfl

lemma standard_faces (σ : Plot E 2) :
    σ.face 0 = σ.pull ![corner 1,corner 2] ∧
    σ.face 1 = σ.pull ![corner 0,corner 2] ∧
    σ.face 2 = σ.pull ![corner 0,corner 1] := by
  have h := faces_triangle σ (corner 0) (corner 1) (corner 2)
  rw [pull2] at h
  exact h

namespace Subdivision

def A : Point 2 := corner 0
def B : Point 2 := corner 1
def C : Point 2 := corner 2
def D := midpoint A B
def E₀ := midpoint A C
def F := midpoint B C
def piece₀ : Fin 3 → Point 2 := ![A,D,E₀]
def piece₁ : Fin 3 → Point 2 := ![D,B,F]
def piece₂ : Fin 3 → Point 2 := ![E₀,F,C]
def central : Fin 3 → Point 2 := ![D,E₀,F]

def subdivide : Chain E 2 →ₗ[ℤ] Chain E 2 :=
  linearCombination ℤ (fun σ => atom (σ.pull piece₀) + atom (σ.pull piece₁) +
    atom (σ.pull piece₂) - atom (σ.pull central))

def rim : Chain E 1 →ₗ[ℤ] Chain E 2 :=
  linearCombination ℤ (fun σ => triangle σ (corner 0) (midpoint (corner 0) (corner 1)) (corner 1))

def cone : Chain E 2 →ₗ[ℤ] Chain E 3 :=
  linearCombination ℤ (fun σ =>
    tetra σ A A D E₀ + tetra σ A D B F + tetra σ A E₀ F C - tetra σ A D E₀ F -
      tetra σ A A B C - tetra σ A B F C + tetra σ A A E₀ C - tetra σ A A D B)

lemma subdivide_atom (σ : Plot E 2) :
    subdivide (atom σ) = atom (σ.pull piece₀) + atom (σ.pull piece₁) +
    atom (σ.pull piece₂) - atom (σ.pull central) := by
  rw [subdivide,atom,linearCombination_single,one_smul]

lemma rim_edge (σ : Plot E n) (a b : Point n) :
    rim (edge σ a b) = triangle σ a (midpoint a b) b := by
  rw [edge,rim,atom,linearCombination_single,one_smul,triangle_pull]
  simp only [bary_midpoint,bary_corner]
  rfl

lemma rim_boundary (σ : Plot E 2) :
    rim (d₂ (atom σ)) =
      triangle σ B F C - triangle σ A E₀ C + triangle σ A D B := by
  have h : atom σ = triangle σ A B C := by rw [triangle,A,B,C,pull2]
  rw [h,d_triangle,map_add,map_sub,rim_edge,rim_edge,rim_edge]
  rfl

set_option maxHeartbeats 600000 in
lemma cone_atom (σ : Plot E 2) :
    d₃ (cone (atom σ)) = subdivide (atom σ) - atom σ - rim (d₂ (atom σ)) := by
  rw [rim_boundary,subdivide_atom,cone,atom,linearCombination_single,one_smul]
  simp only [map_add,map_sub,d_tetra]
  have he : single σ (1:ℤ) = triangle σ A B C := by rw [triangle,A,B,C,pull2]; rfl
  rw [he]
  change _ = triangle σ A D E₀ + triangle σ D B F + triangle σ E₀ F C -
    triangle σ D E₀ F - triangle σ A B C -
    (triangle σ B F C - triangle σ A E₀ C + triangle σ A D B)
  abel

theorem cone_boundary (v : Chain E 2) :
    d₃ (cone v) = subdivide v - v - rim (d₂ v) := by
  have hh := on_support (d₃.comp cone) (subdivide - LinearMap.id - rim.comp d₂) v
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply] at hh
  exact hh (fun σ _ => cone_atom σ)

lemma subdivide_cycle (v : Chain E 2) (h : d₂ v = 0) : d₂ (subdivide v) = 0 := by
  have hz := d₂_d₃ (cone v)
  rwa [cone_boundary,h,map_zero,sub_zero,map_sub,h,sub_zero] at hz

theorem subdivide_iterate (v : Chain E 2) (h : d₂ v = 0) (k : ℕ) :
    d₂ ((⇑subdivide)^[k] v) = 0 ∧
      ∃ u : Chain E 3, d₃ u = (⇑subdivide)^[k] v - v := by
  induction k with
  | zero => exact ⟨h,0,by rw [map_zero,Function.iterate_zero_apply,sub_self]⟩
  | succ k ih =>
    obtain ⟨hc,u,hu⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨subdivide_cycle _ hc,cone ((⇑subdivide)^[k] v) + u,by
      rw [map_add,cone_boundary,hc,map_zero,sub_zero,hu,sub_add_sub_cancel]⟩

end Subdivision
end FiniteOrderTools.AffinePlot
