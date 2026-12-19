import FactorRealResidualGain

/-!
# Qualitative residual bound and the passage to a substitute

At fixed scale, one extra derivative on the original low word costs a
constant times the previous input seminorm. The sole high derivative
of G has the small first-derivative coefficient of R−id.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I] {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {s : ℕ} {L : ℕ → ℝ} {β : ℝ} {σ : Scale}

lemma absorb_residual {x q e C δ : ℝ} (hq : 0 ≤ q) (he : 0 ≤ e) (hc : 1 ≤ C)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (h₀ : δ^4 ≤ 1/2)
    (h : x ≤ q + (δ^4*x + e)) :
    x ≤ (1+C*δ^2)*q + 2*e := by
  have h₁ : 2*δ^4 ≤ δ^2 := by
    have ht : δ^2 ≤ 1/2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg δ)]
  have h₂ : 2*δ^4 ≤ C*δ^2 := h₁.trans (le_mul_of_one_le_left (sq_nonneg _) hc)
  apply le_trans (b := (1+2*δ^4)*q + 2*e)
  · apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-δ^4)
    have h₃ : 1 ≤ (1-δ^4)*(1+2*δ^4) := by nlinarith [show 0 ≤ δ^4 by positivity]
    have h₄ : 1 ≤ (1-δ^4)*2 := by linarith
    linarith only [h,mul_le_mul_of_nonneg_right h₃ hq,mul_le_mul_of_nonneg_right h₄ he]
  · exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl h₂) hq) le_rfl

namespace Input.Small

variable {z : Input μ σ.s L} (H : z.Small σ.δ β) (w : Approx μ σ.s σ.δ β L)
  [Nonempty I]
include H

theorem qualitative (hc : 1 ≤ σ.C) (i : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h, q μ σ.s 0 h ≤ β → q μ σ.s i h ≤ M →
      orderNorm μ (σ.s+(i+1)) (w.residual h) ≤ σ.outer * q μ σ.s (i+1) h + A := by
  let r := σ.s+(i+1)
  have hr : 3 < r := by have := σ.order; unfold r; omega
  obtain ⟨C,hC,h⟩ := compose_endpoints μ (by norm_num : (1:ℝ) ≤ 2) hr
  let B := z.c.W * (L i * M + z.Z i * M)
  have hp := zero_le_one.trans (z.hL i)
  have hq := zero_le_one.trans (z.Z_one i)
  have hw := zero_le_one.trans z.c.hW
  have hd := σ.hd
  have hb : 0 ≤ B := by unfold B; positivity
  let A := C*(L i / σ.δ^2*M+B)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨2*A,by positivity,?_⟩
  intro v hv hvm
  have hraw := H.raw_tight w hv
  have hG := H.G_tight w hv
  have hs : core I ≤ σ.s+i := by have := z.high; omega
  have hR : mass μ (σ.s+i) (w.R v) ≤ L i * M :=
    (w.high i v hv).trans (mul_le_mul_of_nonneg_left hvm hp)
  have hV : mass μ (σ.s+i) (w.G v) ≤ z.Z i * M :=
    (H.G_order w hv i).trans (mul_le_mul_of_nonneg_left hvm hq)
  have hB : L i*M + z.Z i*M ≤ B :=
    le_mul_of_one_le_left (by positivity) z.c.hW
  have hR' : mass μ (σ.s+i) (w.R v) ≤ B :=
    hR.trans ((le_add_of_nonneg_right (by positivity)).trans hB)
  have hV' : mass μ (σ.s+i) (w.G v) ≤ B :=
    hV.trans ((le_add_of_nonneg_left (by positivity)).trans hB)
  have h₀ := H.pow4.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have hy := z.c.low _ hraw
  have hx := z.c.low _ hG
  have hsmall : Second (displacement (w.R v)) B := by
    intro x
    apply (hy.second x).trans
    exact le_min ((H.raw_cap w hv).trans h₀)
      (mul_le_mul_of_nonneg_left (((mass_mono μ hs _).trans hR).trans
        (le_add_of_nonneg_right (by positivity))) hw)
  have hsmall' : Second (displacement (w.G v)) B := by
    intro x
    apply (hx.second x).trans
    exact le_min ((H.G_cap w hv).trans h₀)
      (mul_le_mul_of_nonneg_left (((mass_mono μ hs _).trans hV).trans
        (le_add_of_nonneg_left (by positivity))) hw)
  have he : r-1 = σ.s+i := by unfold r; omega
  have hh := h ((H.G_map w hv).change hG) (displacement_smooth _) hraw hsmall hsmall'
    ((order_le_total μ he.le _).trans hR') ((order_le_total μ he.le _).trans hV')
    (fun x => (hy.first x).trans (H.raw_cap w hv))
  have hi : orderNorm μ r (displacement (w.R v)) ≤ L i / σ.δ^2*M :=
    ((order_le_total μ le_rfl _).trans (w.extra i v hv)).trans
      (mul_le_mul_of_nonneg_left hvm (by positivity))
  have hlast := hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hC))
  rw [w.residual_on hv]
  apply absorb_residual (apply_nonneg _ _) ha hc hd H.upper H.pow4
  have heq := H.residual_identity w hv
  have hest := order_sub μ (field_smooth v)
    ((displacement_smooth (w.R v)).comp (H.G_map w hv).forward)
    (field_unit v).two.compact ((WithinTwo.compact hraw).comp_homeomorph _) r
  rw [← heq] at hest
  rw [q_eq]
  exact hest.trans (add_le_add le_rfl hlast)

end Input.Small

variable [Nonempty I]

theorem low_of_approx {m : ℕ} (h : Approximates μ m) : LowFrequency μ m := by
  obtain ⟨s₀,h₀⟩ := h
  refine ⟨max s₀ (core I+1),?_⟩
  intro s hs
  obtain ⟨d,P,L,hd,hP,hL,hw⟩ := h₀ s ((le_max_left _ _).trans hs)
  obtain ⟨z⟩ := input_exists μ (show core I < s from (le_max_right _ _).trans hs) hL
  obtain ⟨d',hd',had⟩ := z.admissible P hP
  choose K _ hk using z.quantitative
  refine ⟨min d d',P,K,L,lt_min hd hd',hP,?_⟩
  intro σ hσ hc hδ
  subst s
  obtain ⟨w,hm⟩ := hw σ.δ σ.hd (hδ.trans (min_le_left _ _))
  have H := had σ.δ σ.hd (hδ.trans (min_le_right _ _))
  exact ⟨⟨w.first,w.raw,w.residual,w.residual_smooth,H.residual_support w,
    fun _ => w.residual_off,
    ⟨fun i v hv => (hk i H w v hv).1,fun i v hv => (hk i H w v hv).2,H.qualitative w hc⟩,
    H.residual_eval w,fun _ hv => H.equation w hv,w.fixed,w.left,w.right⟩,hm⟩

theorem estimate_of_approx {m : ℕ} (h : Approximates μ m) :
    ∃ J : ℕ, Nonempty (Rapid.Estimate (Space I) 1 J) :=
  estimate_exists_of_low (low_of_approx h)

end HaefligerThurston.Factor.Concrete
