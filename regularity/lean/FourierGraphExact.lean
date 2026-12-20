import FourierGraphProduct
/-!
# Exact destination evaluation and full normalized derivative estimates
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

open ThinArray.Slit.Analysis

lemma projects_inverse {z : Lifts ι} {t : Point m}
    (hp : ∀ r, (torus ι).ρ (g r) = p r) (hv : action z= backward g γ t) :
    Fits (fun x => p (γ t x)) ((torus ι).ρ z⁻¹) := by
  intro x
  obtain ⟨y,rfl⟩ := (project_quotient ι).surjective x
  dsimp only
  rw [map_inv,inv_inv,←hp,←map_inv]
  change descend z (project y) = descend (g (γ t (project y)))⁻¹ (project y)
  rw [descend_project,descend_project,hv];rfl

lemma result_right (p : Point n→Actual ι) (γ : Point m→Ω ι→Point n) (a : Actual ι) :
    result (fun t => p t*a) γ = fun t => result p γ t*a :=
  funext fun t => right (fun x => p (γ t x)) _

lemma normalized_eq (p : Point n→Actual ι) (γ : Point m→Ω ι→Point n) :
    normalizeAt (result (normalizeAt p) γ) = normalizeAt (result p γ) := by
  unfold normalizeAt
  rw [result_right]
  funext t
  simp [mul_assoc]

def Smooth (d : ℝ) (A : ℕ→ℝ) (p : Point n→Actual ι) :=
  ∃ g : Point n→Lifts ι, (∀ t, (torus ι).ρ (g t)=p t) ∧ Controlled d A g

structure Ready (d : ℝ) (A B : ℕ→ℝ) : Prop where
  ha : ∀ r, 0≤A r
  hb : ∀ r, 0≤B r
  hd : 0≤d
  hu : d≤1
  input : d*A 1 ≤ 1/2
  composed : d*inverseCost A B 1 ≤ 1/2

def output (A B : ℕ→ℝ) := mulCost (forwardCost A B) (inverseCost A B)

namespace Ready
variable (a : Ready d A B)
include a

lemma inverse_nn (r : ℕ) : 0≤ inverseCost A B r := cost_nn (fee_nn a.ha) a.hb r
lemma forward_nn (r : ℕ) : 0≤forwardCost A B r := fee_nn a.inverse_nn r
lemma output_nn (r : ℕ) : 0≤output A B r := mul_nn a.forward_nn a.inverse_nn r

lemma precise [Nonempty ι] (c : Parametric B γ)
    (hp : ∀ t, (torus ι).ρ (g t)=p t) (v : Controlled d A g) :
    ∃ u : Point m→Lifts ι, (∀ t, (torus ι).ρ (u t)=result p γ t) ∧
      (∀ t, action (u t)⁻¹ = backward g γ t) ∧ Controlled d (forwardCost A B) u ∧
      Controlled d (inverseCost A B) (fun t => (u t)⁻¹) := by
  obtain ⟨z,e,h⟩ := inverse_field v c a.ha a.hd a.hu a.input a.composed
  exact ⟨fun t => (z t)⁻¹,fun t => (eval_of (projects_inverse hp (e t))).symm,
    fun t => by rw [inv_inv];exact e t,h.inverse a.inverse_nn a.hd a.hu a.composed,
    by simpa only [inv_inv] using h⟩

theorem transfer [Nonempty ι] (c : Parametric B γ)
    (h : Smooth d A (normalizeAt p)) :
    (∀ t, Fits (fun x => p (γ t x)) (result p γ t)) ∧
      Smooth d (output A B) (normalizeAt (result p γ)) := by
  obtain ⟨g,hp,v⟩ := h
  obtain ⟨u,hu,e,b,f⟩ := a.precise c hp v
  constructor
  · intro t
    have he := projects_inverse hp (e t)
    rw [inv_inv,hu] at he
    have h₀ := he.mul (p (corner 0))
    unfold normalizeAt at h₀
    simp only [result_right,mul_assoc,inv_mul_cancel,mul_one] at h₀
    exact h₀
  · rw [←normalized_eq]
    exact ⟨normalize u,normalize_projects hu,b.normalize f a.inverse_nn a.hu⟩

end Ready

end HaefligerThurston.Fourier.Graph
