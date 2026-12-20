import FiniteCritical.ExtendBudget
import FiniteCritical.CoverActive
import FiniteCritical.Reproduce

/-!
# The concentration factorization on a prescribed exceptional set

The kernel and the grid furnish both comparison polynomials. An integral
estimate is needed only on balls containing an exterior point.
-/

noncomputable section
namespace Critical.Extend

open Metric Set MeasureTheory Equiv
open Critical.Overlap Critical.GridBuild Critical.Reproduce

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [Nontrivial X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {I : Type*}
    {r M : ℕ} {K C ε : ℝ} {E : Set X} {P : Grid I E r M K}
    {D : Perm X} {f : X → X}

theorem on_set (W : Kernel μ r) (hg : Regular P) (hr : 1 ≤ r) (hC : 1 ≤ C)
    (he : 0 < ε) (hs : ε ≤ cutoff r C)
    (hD : Small r (1/2) (C*ε) D) (hd : (D : X → X) - id = f)
    (hB : E ⊆ closedBall (0:X) (5/8))
    (hoff : ∀ x, x ∉ E → ‖iteratedFDeriv ℝ r f x‖ ≤ levelCoeff W M K * ε)
    (havg : ∀ (c : X) (s : ℝ), 0 < s → (∃ y ∈ ball c s, y ∉ E) →
      (∫ x in ball c s, ‖iteratedFDeriv ℝ r f x‖ ∂μ) ≤
        levelCoeff W M K * ε * μ.real (ball c s)) :
    ∃ G H : Perm X, D = G*H ∧ Small r 1 (ε/8) G ∧ Small r 1 (bound r C * ε) H ∧
      Flat E ((H : X → X)-id) r (bound r C * ε) := by
  have hf : ContDiff ℝ r f := hd ▸ hD.regular.sub contDiff_id
  have ha := (mul_pos (level_pos W M P.constant) he).le
  have hm := little_from_matching W hg hf (Cover.active_matching W hg hr hf)
  have ht := top_from_low W hg hf ha (fun x hx =>
    Cover.active_small W hg hr hf ha hx
      (havg x (2 * depth E x) (mul_pos (by norm_num) (hg.depth_pos x hx)) (hg.outside x hx)))
  exact concentrated W hg hr hC he hs hD hd hB ht hoff hm

theorem from_bad_sets (μ : Measure X) [μ.IsAddHaarMeasure] (hr : 1 ≤ r)
    (bad : ∀ a d : ℝ, 0 < a → 0 < d → ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : ℝ, 0 < ε → ∀ f : X → X, ContDiff ℝ r f →
      (∀ x ∉ closedBall (0:X) (1/2), f x = 0) →
      (∫ x, ‖iteratedFDeriv ℝ r f x‖^2 ∂μ) ≤ 4 * (δ*ε)^2 →
      ∃ E : Set X, IsOpen E ∧ E ⊆ closedBall 0 (5/8) ∧ μ E ≤ ENNReal.ofReal d ∧
        (∀ x ∉ E, ‖iteratedFDeriv ℝ r f x‖ ≤ a*ε) ∧
        (∀ (c : X) (s : ℝ), 0 < s → (∃ y ∈ ball c s, y ∉ E) →
          (∫ z in ball c s, ‖iteratedFDeriv ℝ r f z‖ ∂μ) ≤ a*ε * μ.real (ball c s))) :
    Prepared μ r := by
  intro C hC
  refine ⟨bound r C,bound_ge r hC,?_⟩
  let W := kernel μ r
  obtain ⟨M,K,hK,hgrid⟩ := exists_regular_grid X r
  intro d hd
  obtain ⟨δ,hδ,hbad⟩ := bad (levelCoeff W M K) d (level_pos W M hK) hd
  refine ⟨δ,cutoff r C,hδ,cutoff_pos r hC,?_⟩
  intro ε he hs D hD hsmall
  let f := (D : X → X) - id
  have hf : ContDiff ℝ r f := hD.regular.sub contDiff_id
  have ho : ∀ x ∉ closedBall (0:X) (1/2), f x = 0 :=
    fun x hx => sub_eq_zero.mpr (hD.supp x hx)
  obtain ⟨E,hE,hB,hvol,hoff,havg⟩ := hbad ε he f hf ho hsmall
  obtain ⟨I,P,hg⟩ := hgrid E hE (hB.trans (closedBall_subset_closedBall (by norm_num)))
  obtain ⟨G,H,h⟩ := on_set W hg hr hC he hs hD (f:=f) rfl hB hoff havg
  exact ⟨E,G,H,hE,hB,hvol,h⟩

end Critical.Extend
