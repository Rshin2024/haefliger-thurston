import FiniteDirect.AffinePlotChains
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Comparison with Mathlib's unnormalized integral bar differential
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot
open Rapid Finsupp groupHomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pair (σ : Plot E 2) : Diff E × Diff E :=
  (σ.val (corner 0) * (σ.val (corner 1))⁻¹,σ.val (corner 1))

def read₁ : Chain E 1 →ₗ[ℤ] (Diff E →₀ ℤ) :=
  linearCombination ℤ (fun σ => single (σ.val (corner 0)) 1)

def read₂ : Chain E 2 →ₗ[ℤ] ((Diff E × Diff E) →₀ ℤ) :=
  linearCombination ℤ (fun σ => single (pair σ) 1)

lemma read₁_atom (σ : Plot E 1) : read₁ (atom σ) = single (σ.val (corner 0)) 1 := by
  rw [read₁,atom,linearCombination_single,one_smul]

lemma read₂_atom (σ : Plot E 2) : read₂ (atom σ) = single (pair σ) 1 := by
  rw [read₂,atom,linearCombination_single,one_smul]

lemma pair_face₀ (σ : Plot E 2) : (σ.face 0).val (corner 0) = (pair σ).2 := by
  rw [Plot.face_vertex]
  change σ.val (corner 1) * (σ.val (last 2))⁻¹ = σ.val (corner 1)
  rw [σ.based,inv_one,mul_one]

lemma pair_face₁ (σ : Plot E 2) : (σ.face 1).val (corner 0) = (pair σ).1 * (pair σ).2 := by
  rw [Plot.face_vertex]
  change σ.val (corner 0) * (σ.val (last 2))⁻¹ =
    σ.val (corner 0) * (σ.val (corner 1))⁻¹ * σ.val (corner 1)
  rw [σ.based,inv_one,mul_one,inv_mul_cancel_right]

lemma pair_face₂ (σ : Plot E 2) : (σ.face 2).val (corner 0) = (pair σ).1 := by
  rw [Plot.face_vertex]
  rfl

theorem read_boundary (v : Chain E 2) :
    d₂₁ (Rep.trivial ℤ (Diff E) ℤ) (read₂ v) = read₁ (d₂ v) := by
  apply on_support ((d₂₁ (Rep.trivial ℤ (Diff E) ℤ)).hom.comp read₂) (read₁.comp d₂) v
  intro σ _
  change d₂₁ (Rep.trivial ℤ (Diff E) ℤ) (read₂ (atom σ)) = read₁ (d₂ (atom σ))
  rw [read₂_atom,d₂₁_single,Rep.trivial_ρ_apply,d₂_atom,map_add,map_sub,
    read₁_atom,read₁_atom,read₁_atom,pair_face₀,pair_face₁,pair_face₂]

lemma supported_linear {X Y : Type} (f : (X →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ))
    (v : X →₀ ℤ) {s : Set Y}
    (h : ∀ x ∈ v.support, f (single x 1) ∈ supported ℤ ℤ s) :
    f v ∈ supported ℤ ℤ s := by
  have he : v = ∑ i ∈ v.support, v i • single i (1:ℤ) := by
    simp only [smul_single,smul_eq_mul,mul_one]
    exact v.sum_single.symm
  rw [he,map_sum]
  exact Submodule.sum_mem _ (fun i hi => by rw [map_smul]; exact Submodule.smul_mem _ _ (h i hi))

lemma read_support (v : Chain E 2) {s : Set (Diff E × Diff E)}
    (h : ∀ σ ∈ v.support, pair σ ∈ s) : ∀ p ∈ (read₂ v).support, p ∈ s := by
  have hs : read₂ v ∈ supported ℤ ℤ s := by
    apply supported_linear read₂ v
    intro σ hσ
    change read₂ (atom σ) ∈ _
    rw [read₂_atom]
    exact single_mem_supported ℤ 1 (h σ hσ)
  exact fun _ hp => hs hp

variable [FiniteDimensional ℝ E]

def realize₂ : ((Diff E × Diff E) →₀ ℤ) →ₗ[ℤ] Chain E 2 :=
  linearCombination ℤ (fun p => atom (bar₂ p.1 p.2))

def realize₃ : ((Diff E × Diff E × Diff E) →₀ ℤ) →ₗ[ℤ] Chain E 3 :=
  linearCombination ℤ (fun p => atom (bar₃ p.1 p.2.1 p.2.2))

lemma realize_read (σ : Plot E 2) :
    realize₂ (read₂ (atom σ)) = atom (bar₂ (pair σ).1 (pair σ).2) := by
  rw [read₂_atom,realize₂,linearCombination_single,one_smul]

theorem realized_boundary (w : (Diff E × Diff E × Diff E) →₀ ℤ)
    (h : ∀ p ∈ w.support, small p.1 ∧ small p.2.1 ∧ small p.2.2) :
    d₃ (realize₃ w) = realize₂ (d₃₂ (Rep.trivial ℤ (Diff E) ℤ) w) := by
  apply on_support (d₃.comp realize₃)
    (realize₂.comp (d₃₂ (Rep.trivial ℤ (Diff E) ℤ)).hom) w
  rintro ⟨x,y,z⟩ hx
  obtain ⟨a,b,c⟩ := h _ hx
  change d₃ (realize₃ (single (x,y,z) 1)) =
    realize₂ (d₃₂ (Rep.trivial ℤ (Diff E) ℤ) (single (x,y,z) 1))
  rw [d₃₂_single,Rep.trivial_ρ_apply]
  change d₃ (realize₃ (single (x,y,z) 1)) =
    realize₂ (single (y,z) 1 - single (x*y,z) 1 + single (x,y*z) 1 - single (x,y) 1)
  simp only [realize₃,realize₂,map_sub,map_add,linearCombination_single,one_smul,
    d₃_atom,face_zero a b c,face_one a b c,face_two a b c,face_three a b c]

end FiniteOrderTools.AffinePlot
