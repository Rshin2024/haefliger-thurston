import FactorGNProduct
import FactorCutoff
import FactorDiscard

/-!
# Applying interpolation to every lower factor of the chain rule

g is the outer displacement. The smooth homeomorphism T differs from
a fixed affine map by an inner displacement u. Only the agreement
of their derivatives in orders at least two is needed.
-/

noncomputable section
namespace HaefligerThurston.Factor.Partitions
open GN Coordinates Set MeasureTheory Metric
open scoped Topology ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {B K : Set (Space I)} {r : ℕ} {M J A H : ℝ}

structure Controls (μ : Measure (Space I)) (B K : Set (Space I)) (r : ℕ) (M J A H : ℝ)
    (g u : Space I → Space I) (T : Space I ≃ₜ Space I) : Prop where
  low : 0 < A
  small : A ≤ 1
  high : A ≤ H
  outer : ContDiff ℝ ∞ g
  inner : ContDiff ℝ ∞ u
  trans : ContDiff ℝ ∞ (⇑T)
  inverse : ContDiff ℝ ∞ (⇑T.symm)
  zero_g : ∀ x ∉ B, g x = 0
  zero_u : ∀ x ∉ B, u x = 0
  outside : ∀ x ∉ K, T x ∉ B
  d2_g : ∀ x, ‖components I g 2 x‖ ≤ A
  d2_u : ∀ x, ‖components I u 2 x‖ ≤ A
  top_g : orderNorm μ (r-1) g ≤ H
  top_u : orderNorm μ (r-1) u ≤ H
  first : ∀ x, ‖fderiv ℝ T x‖ ≤ M
  jacobian : ∀ y, |(fderiv ℝ T.symm y).det| ≤ J
  affine : ∀ d : ℕ, 2 ≤ d → ∀ x, iteratedFDeriv ℝ d T x = iteratedFDeriv ℝ d u x

lemma degree_majorant (μ : Measure (Space I)) [μ.IsAddHaarMeasure] (hB : IsCompact B)
    (hr : 3 < r) (d : ℕ) (hd : 2 ≤ d) (hd' : d ≤ r-1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A H : ℝ), 0 < A → 0 < H →
      ∀ f : Space I → Space I, ContDiff ℝ ∞ f → (∀ x ∉ B, f x = 0) →
      (∀ x, ‖components I f 2 x‖ ≤ A) → orderNorm μ (r-1) f ≤ H →
      Majorizes μ A H (exponent r d) C (fun x => ‖iteratedFDeriv ℝ d f x‖) := by
  have h := operator_interpolation μ hB 2 (m := r-3) (j := d-2) (by omega) (by omega)
  rw [show 2+(r-3) = r-1 by omega,show 2+(d-2) = d by omega] at h
  exact h

omit [DecidableEq I] in
lemma inner_direction {n : ℕ} (F : Space I → Space I) (x : Space I)
    (v : Fin n → Space I) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖iteratedFDeriv ℝ n F x v‖ ≤ ‖iteratedFDeriv ℝ n F x‖ := by
  apply ((iteratedFDeriv ℝ n F x).le_opNorm v).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hv i)

lemma new_factors (μ : Measure (Space I)) [μ.IsAddHaarMeasure] (hB : IsCompact B)
    (hr : 3 < r) (hJ : 1 ≤ J) {c : OrderedFinpartition r}
    (hc : c ∈ middle (show 1 < r by omega)) :
    ∃ C : Option (Active c) → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ {g u : Space I → Space I} {T : Space I ≃ₜ Space I} {A H : ℝ},
      Controls μ B K r M J A H g u T →
      ∀ v : Fin r → Space I, (∀ i, ‖v i‖ ≤ 1) →
      ∀ i, Majorizes μ A H (exponent r (order c i)) (C i)
        (fun x => factor g T x v c i) := by
  obtain ⟨hl,hu,_,_⟩ := middle_budget hc
  choose D hd h using fun i => degree_majorant μ hB hr (order c i) (hl i) (hu i)
  let C : Option (Active c) → ℝ := fun i => match i with
    | none => D none * J
    | some t => D (some t)
  refine ⟨C,?_,?_⟩
  · rintro (_|i)
    · exact mul_nonneg (hd none) (zero_le_one.trans hJ)
    · exact hd _
  intro g u T A H hT v hv i
  have hh := hT.low.trans_le hT.high
  cases i with
  | none =>
    have he := h none A H hT.low hh g hT.outer hT.zero_g hT.d2_g hT.top_g
    have hθ : exponent r (order c none) ≤ 1 := by
      unfold exponent
      apply (div_le_one (by exact_mod_cast (show 0 < r-3 by omega) :
        (0:ℝ) < ↑(r-3 : ℕ))).mpr
      have := hu none
      exact_mod_cast (show order c none - 2 ≤ r-3 by omega)
    exact he.pull (hd none) hθ T (fderiv ℝ T.symm)
      (fun x => (hT.inverse.differentiable (by simp) x).hasFDerivAt) hJ hT.jacobian
  | some i =>
    have he := h (some i) A H hT.low hh u hT.inner hT.zero_u hT.d2_u hT.top_u
    apply he.mono (fun _ => norm_nonneg _)
    intro x
    change ‖iteratedFDeriv ℝ (c.partSize i.val) T x (v ∘ c.emb i.val)‖ ≤ _
    rw [hT.affine _ i.property]
    exact inner_direction u x _ (fun _ => hv _)

variable {g u : Space I → Space I} {T : Space I ≃ₜ Space I}

omit [μ.IsAddHaarMeasure] in
lemma term_support (hB : IsClosed B) (hT : Controls μ B K r M J A H g u T)
    (hr : 0 < r) (c : OrderedFinpartition r) (v : Fin r → Space I)
    (x : Space I) (hx : x ∉ K) : term g T x v c = 0 := by
  have he : g =ᶠ[𝓝 (T x)] fun _ => 0 := by
    filter_upwards [hB.isOpen_compl.mem_nhds
      (show T x ∈ Bᶜ from hT.outside x hx)] with y hy
    exact hT.zero_g _ hy
  rw [term,(he.iteratedFDeriv ℝ c.length).eq_of_nhds,
    iteratedFDeriv_const_of_ne (c.length_pos hr).ne']
  rfl

end HaefligerThurston.Factor.Partitions
