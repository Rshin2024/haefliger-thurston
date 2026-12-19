import AffinePlotPrism

/-!
# From a local bar filling to exactness of smooth plot chains

The radius enclosing the given finite cycle is fixed before the input
neighborhood of the bar filling is chosen. Subdivision depth is chosen
last, using joint continuity on the compact simplex at the selected order.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot
open Rapid Finsupp groupHomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma AtLevel.pair_mem {b m : ℕ} {σ : Plot E 2} (h : AtLevel b m 0 σ) :
    (pair σ).1 ∈ (scale E).U b m ∧ (pair σ).2 ∈ (scale E).U b m := by
  refine ⟨(h.all (corner 0) (corner 1)).1,?_⟩
  have hh := (h.all (corner 1) (last 2)).1
  rw [σ.based,inv_one,mul_one] at hh
  exact hh

theorem straighten (v : Chain E 2) (hv : d₂ v = 0) :
    ∃ b : ℕ, ∀ m : ℕ, ∃ w : (Diff E × Diff E) →₀ ℤ,
      d₂₁ (Rep.trivial ℤ (Diff E) ℤ) w = 0 ∧
      (∀ p ∈ w.support, p.1 ∈ (scale E).U b m ∧ p.2 ∈ (scale E).U b m) ∧
      ∃ t : Chain E 3, d₃ t = realize₂ w - v := by
  obtain ⟨b,hb⟩ := Subdivision.small_representative v hv
  refine ⟨b,?_⟩
  intro m
  obtain ⟨z,hz,hs,t,ht⟩ := hb m
  refine ⟨read₂ z,by rw [read_boundary,hz,map_zero],?_,Prism.trianglePrism z + t,?_⟩
  · exact read_support z (s := {p : Diff E × Diff E |
      p.1 ∈ (scale E).U b m ∧ p.2 ∈ (scale E).U b m}) (fun σ hσ => (hs σ hσ).pair_mem)
  · rw [map_add,Prism.boundary z (fun σ hσ => (hs σ hσ).thin),hz,map_zero,sub_zero,
      ht,sub_add_sub_cancel]

/-- Only triples of small entries are required from the bar filling. -/
theorem exact_of_local
    (fill : ∀ b : ℕ, ∃ m, ∀ w : (Diff E × Diff E) →₀ ℤ,
      d₂₁ (Rep.trivial ℤ (Diff E) ℤ) w = 0 →
      (∀ p ∈ w.support, p.1 ∈ (scale E).U b m ∧ p.2 ∈ (scale E).U b m) →
      ∃ u : (Diff E × Diff E × Diff E) →₀ ℤ, d₃₂ (Rep.trivial ℤ (Diff E) ℤ) u = w ∧
        ∀ p ∈ u.support, small p.1 ∧ small p.2.1 ∧ small p.2.2) :
    (d₂ (E := E)).ker = (d₃ (E := E)).range := by
  ext v
  constructor
  · intro hv
    obtain ⟨b,hb⟩ := straighten v hv
    obtain ⟨m,hm⟩ := fill b
    obtain ⟨w,hw,hs,t,ht⟩ := hb m
    obtain ⟨u,hu,hsmall⟩ := hm w hw hs
    exact ⟨realize₃ u - t,by rw [map_sub,realized_boundary u hsmall,hu,ht,sub_sub_cancel]⟩
  · rintro ⟨u,rfl⟩
    exact d₂_d₃ u

end HaefligerThurston.AffinePlot
