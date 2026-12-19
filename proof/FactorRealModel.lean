import FactorRealFixed

/-!
# Simultaneous choice of the geometric data

A model selects the atlas estimates and the fixed affine entries. For
every sufficiently small scale those entries are chosen before any
residual. The same order-independent finite threshold controls all
transport, composition and suffix estimates.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure] (a : Atlas (Space I))

structure Model where
  est : Estimate μ a
  suf : SuffixEstimate μ a
  d : ℝ
  W : ℝ
  left : ℕ → ℝ
  hd : 0 < d
  he : est.W ≤ W
  hs : suf.W ≤ W
  hl : ∀ r, 1 ≤ left r
  build : ∀ δ, 0 < δ → δ ≤ d → ∃ A : Fin a.m → Disk (Space I),
    (∀ r, 2 ≤ r → ∀ i, orderNorm μ r (displacement (A i)) ≤ left r * δ ∧
      orderNorm μ r (displacement (A i)⁻¹) ≤ left r * δ) ∧
    ∀ g : Space I → Space I, ContDiff ℝ ∞ g →
      (∀ x, 1+δ/8 < ‖x‖ → g x = 0) → W * total μ (2*bottom I+1) g ≤ δ^2 →
      ∃ (η ε : ℝ) (b : Data a δ η ε g), b.Fits A ∧ ε ≤ δ^2

theorem model_exists [Nonempty I] : Nonempty (Model μ a) := by
  obtain ⟨est⟩ := estimates_exist μ a
  obtain ⟨suf⟩ := suffix_estimates μ a
  obtain ⟨d,U,_,_,u,hd,hU,_,_,hu,h⟩ := a.real_build μ
  obtain ⟨d',hd',hf⟩ := fixed_orders μ hu
  choose! L hL hl using hf
  let W := max U (max est.W suf.W)
  have hw : U ≤ W := le_max_left _ _
  have hw' := zero_le_one.trans (hU.trans hw)
  refine ⟨⟨est,suf,min d d',W,fun r => max 1 (L r),lt_min hd hd',
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),fun _ => le_max_left _ _,?_⟩⟩
  intro δ hδ hδ'
  obtain ⟨A,hA,hg⟩ := h δ hδ (hδ'.trans (min_le_left _ _))
  refine ⟨hA.disks,?_,?_⟩
  · intro r hr i
    simpa only [max_eq_right (hL r hr)] using
      hl r hr hδ.le (hδ'.trans (min_le_right _ _)) i (hA.disks i) (hA.disks_displacement i)
  · intro g hs hk hb
    have hB : U * total μ (2*bottom I) g ≤ δ^2 :=
      (mul_le_mul hw (total_mono μ (Nat.le_succ _) _) (total_nn ..) hw').trans hb
    obtain ⟨η,ε,b,he,_,hε,_⟩ := hg g hs hk hB
    exact ⟨η,ε,b,b.fits_extensions hA he,hε⟩

variable {μ a} {σ : Scale} {β : ℝ} {K L : ℕ → ℝ} {g : Jet I → Space I → Space I}

/-- Numerical inequalities only. Once a model is chosen, these are
independent of all moving group elements. -/
structure Ready (z : Model μ a) (σ : Scale) (β : ℝ) (K L : ℕ → ℝ) : Prop where
  dimension : σ.n = Module.finrank ℝ (Space I)
  order : 2*bottom I + 1 < σ.s
  leading : z.est.C ≤ σ.C
  scale : σ.δ ≤ z.d
  k : ∀ i, z.est.K (σ.s+i) ≤ K i
  affine : ∀ i, z.left (σ.s+i) ≤ L i
  suffix : ∀ i, z.suf.cost σ.s i K ≤ L i
  cap : z.W * K 0 * β ≤ 1
  positive : 0 ≤ β

namespace Ready

variable {z : Model μ a} (h : Ready z σ β K L)
include h

omit [μ.IsAddHaarMeasure] in
lemma k_one (i : ℕ) : 1 ≤ K i := (z.est.hK _).trans (h.k i)
omit [μ.IsAddHaarMeasure] in
lemma l_one (i : ℕ) : 1 ≤ L i := (z.hl _).trans (h.affine i)
omit [μ.IsAddHaarMeasure] in
lemma cap_est : z.est.W * K 0 * β ≤ 1 :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z.he
    (zero_le_one.trans (h.k_one 0))) h.positive).trans h.cap
omit [μ.IsAddHaarMeasure] in
lemma cap_suf : z.suf.W * K 0 * β ≤ 1 :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z.hs
    (zero_le_one.trans (h.k_one 0))) h.positive).trans h.cap

/-- One family of affine entries works for all admissible residuals. -/
theorem choose_affine :
    ∃ A : Fin a.m → Disk (Space I),
      (∀ i j, N μ σ.s i (A j) ≤ L i * σ.δ ∧ N μ σ.s i (A j)⁻¹ ≤ L i * σ.δ) ∧
      ∀ g : Jet I → Space I → Space I, Residual μ σ β K g →
        (∀ v, ContDiff ℝ ∞ (g v)) →
        (∀ v x, 1+σ.δ/8 < ‖x‖ → g v x = 0) →
        (∀ v, β < q μ σ.s 0 v → g v = 0) →
        ∃ (η ε : Jet I → ℝ) (b : ∀ v, Data a σ.δ (η v) (ε v) (g v)),
          (∀ v, (b v).Fits A) ∧ ∀ v, ε v ≤ σ.δ^2 := by
  obtain ⟨A,ha,hb⟩ := z.build σ.δ σ.hd h.scale
  refine ⟨A,?_,?_⟩
  · intro i j
    obtain ⟨hf,hi⟩ := ha (σ.s+i) (by have := σ.order; omega) j
    have hx := mul_le_mul_of_nonneg_right (h.affine i) σ.hd.le
    exact ⟨hf.trans hx,hi.trans hx⟩
  · intro g hg hs hk hz
    have hW := zero_le_one.trans (z.est.hW.trans z.he)
    have H (v : Jet I) : z.W * total μ (2*bottom I+1) (g v) ≤ σ.δ^2 := by
      rcases le_or_gt (q μ σ.s 0 v) β with hv|hv
      · exact hg.budget hW (zero_le_one.trans (h.k_one 0)) h.order h.cap v hv
      · rw [hz v hv]
        simp only [total,order_zero,Finset.sum_const_zero,mul_zero]
        exact sq_nonneg _
    choose η ε b hf he using fun v => hb (g v) (hs v) (hk v) (H v)
    exact ⟨η,ε,b,hf,he⟩

end Ready
end HaefligerThurston.Factor.Concrete
