import FactorRealExpansion

/-!
# A simultaneous construction before the input is known

The first entries are chosen once per scale. They are smooth compactly
supported extensions with a fixed displacement multiplied by δ. One
finite low-order input bound suffices for existence of all nonlinear
transports and for the estimate at every higher order.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry
open MeasureTheory Set Metric Coordinates Data
open scoped ContDiff

namespace Atlas

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure] (a : Atlas (Space I))

/-- The fixed affine extensions, including the exact displacement. -/
structure Extensions (δ : ℝ) (u : Fin a.m → Space I → Space I)
    (A : Fin a.m → Space I ≃ₜ Space I) : Prop where
  small : δ ≤ 1/64
  action : ∀ i x, ‖x‖ ≤ 2 → A i x = expand δ (a.p i) x
  smooth : ∀ i, ContDiff ℝ ∞ (⇑(A i)) ∧ ContDiff ℝ ∞ (⇑(A i).symm)
  inside : ∀ i x, 3 ≤ ‖x‖ → A i x = x
  value : ∀ i x, A i x = x + δ • u i x

omit [DecidableEq I] in
theorem real_extensions :
    ∃ (d : ℝ) (u : Fin a.m → Space I → Space I), 0 < d ∧
      (∀ i, ContDiff ℝ ∞ (u i) ∧ HasCompactSupport (u i)) ∧
      ∀ δ, 0 < δ → δ ≤ d →
        ∃ A : Fin a.m → Space I ≃ₜ Space I, a.Extensions δ u A := by
  choose u d hs hk hd ha using fun i => extension (a.p i)
  have hn : (Finset.univ : Finset (Fin a.m)).Nonempty := by
    by_contra h
    have hz := a.cover 0 (by norm_num)
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hz
    exact zero_ne_one hz
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image _ d hn
  refine ⟨min (1/64) (d i),u,lt_min (by norm_num) (hd i),fun j => ⟨hs j,hk j⟩,?_⟩
  intro δ hδ hδ'
  choose A hs' ht hv hc hK using fun j => ha j δ hδ
    (hδ'.trans ((min_le_right ..).trans (hi j (Finset.mem_univ j))))
  exact ⟨A,hδ'.trans (min_le_left ..),hc,fun j => ⟨hs' j,ht j⟩,hK,hv⟩

/-- The constants are fixed before δ, and A is fixed before g.
The same b satisfies every displayed estimate. -/
theorem real_build :
    ∃ (d W C : ℝ) (D : ℕ → ℝ) (u : Fin a.m → Space I → Space I),
      0 < d ∧ 1 ≤ W ∧ 0 ≤ C ∧ (∀ r, 0 ≤ D r) ∧
      (∀ i, ContDiff ℝ ∞ (u i) ∧ HasCompactSupport (u i)) ∧
      ∀ δ, 0 < δ → δ ≤ d →
        ∃ A : Fin a.m → Space I ≃ₜ Space I, a.Extensions δ u A ∧
          ∀ g : Space I → Space I, ContDiff ℝ ∞ g →
          (∀ x, 1+δ/8 < ‖x‖ → g x = 0) →
          W * Coordinates.total μ (2*bottom I) g ≤ δ^2 →
          ∃ (η ε : ℝ) (b : Data a δ η ε g), b.A = A ∧ η ≤ δ^2 ∧ ε ≤ δ^2 ∧
            ∀ r : ℕ, 2*bottom I < r →
              orderNorm μ r b.output ≤
                expansion (Module.finrank ℝ (Space I)) r C δ * orderNorm μ r g +
                D r * Coordinates.total μ (r-1) g ∧
              Coordinates.total μ r b.output ≤ D r * Coordinates.total μ r g := by
  obtain ⟨d,u,hd,hu,hext⟩ := a.real_extensions
  obtain ⟨L,hL,hQ⟩ := a.cumulative
  obtain ⟨K,hK,hg⟩ := low_uniform μ
  obtain ⟨B,C,hB,hC,hexp⟩ := real_expansion μ a
  choose! D hD hd' using hexp
  let W := max B (L*K)
  have hBK : B ≤ W := le_max_left _ _
  have hLK : L*K ≤ W := le_max_right _ _
  have hk := zero_le_one.trans hK
  have hl := zero_le_one.trans hL
  have hKW := (le_mul_of_one_le_left hk hL).trans hLK
  refine ⟨d,W,C,fun r => max 0 (D r),u,hd,hB.trans hBK,hC,fun _ => le_max_left _ _,hu,?_⟩
  intro δ hδ hδ'
  obtain ⟨A,hA⟩ := hext δ hδ hδ'
  refine ⟨A,hA,?_⟩
  intro g smooth hs hw
  let H := Coordinates.total μ (2*bottom I) g
  let η := K*H
  have hH : 0 ≤ H := total_nn ..
  have hη : 0 ≤ η := mul_nonneg hk hH
  have hη' : η ≤ δ^2 := (mul_le_mul_of_nonneg_right hKW hH).trans hw
  have hε : L*η ≤ δ^2 := by
    rw [show L*η = L*K*H from (mul_assoc ..).symm]
    exact (mul_le_mul_of_nonneg_right hLK hH).trans hw
  have hδ₂ : δ^2 ≤ δ/8 := by nlinarith [hA.small]
  have hδ₃ : δ^2 ≤ 1/2 := by linarith [hA.small]
  have hsmall := hg g smooth (fun x hx => hs x (by linarith [hA.small]))
  rw [budget_bottom] at hsmall
  have h₀ (x : Space I) : ‖g x‖ ≤ η := by
    simpa only [norm_iteratedFDeriv_zero] using
      (array_to_op smooth 0 x).trans (hsmall 0 (Nat.zero_le _) x)
  have h₁ (x : Space I) : ‖fderiv ℝ g x‖ ≤ η := by
    simpa only [norm_iteratedFDeriv_one] using
      (array_to_op smooth 1 x).trans (hsmall 1 (by unfold bottom; omega) x)
  obtain ⟨Q,hq⟩ := hQ η hη (by linarith) g smooth h₀ h₁
  let b : Data a δ η (L*η) g :=
    ⟨A,Q,hδ,hA.small,hη,hη'.trans hδ₂,mul_nonneg hl hη,hε.trans hδ₃,
      hA.action,hA.smooth,fun j => ⟨(hq j).1,(hq j).2.1⟩,fun j => (hq j).2.2.1,
      fun j => (hq j).2.2.2,smooth,h₀,hs⟩
  refine ⟨η,L*η,b,rfl,hη',hε,?_⟩
  intro r hr
  simp only [max_eq_right (hD r hr)]
  exact hd' r hr b ((mul_le_mul_of_nonneg_right hBK hH).trans (hw.trans (by linarith))) hε

end Atlas
end HaefligerThurston.Factor.Geometry
