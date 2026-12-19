import FactorRealIteration

/-!
# The one-step estimate on the actual smooth unit-ball jet space

The two subgoals Bounds.fragment and Bounds.compose are supplied by
the constructed maps. The qualitative bound on the lower term follows
from the preceding quantitative residual estimates.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data
open scoped ContDiff

abbrev Jet (I : Type*) [Fintype I] :=
  ↥(Jets.sections (V := Level I) (curry I) (closedBall (0:Space I) 1))

variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  (a : Atlas (Space I))

def q (s i : ℕ) : Seminorm ℝ (Jet I) :=
  Jets.homogeneous μ (D := curry I) (isCompact_closedBall (0:Space I) 1) (s+i)

lemma q_eq (s i : ℕ) (h : Jet I) : q μ s i h = orderNorm μ (s+i) (field h) :=
  (orderNorm_field μ (isCompact_closedBall ..) h _).symm

omit [DecidableEq I] in
lemma field_unit (h : Jet I) : WithinOne (field h) := by
  intro x hx
  exact field_supported h x (by simpa [mem_closedBall_zero_iff] using hx)

/-- Chosen once, before scale and target. The existence proof below
uses the concrete transport theorem. -/
structure Estimate where
  W : ℝ
  C : ℝ
  K : ℕ → ℝ
  hW : 1 ≤ W
  hC : 1 ≤ C
  hK : ∀ r, 1 ≤ K r
  valid : ∀ r : ℕ, 2*bottom I + 1 < r →
    ∀ {δ η ε : ℝ} {g y : Space I → Space I} (b : Data a δ η ε g),
      W * total μ (2*bottom I+1) g ≤ δ^2 → ε ≤ δ^2 →
      ContDiff ℝ ∞ y → WithinOne y → W * total μ (2*bottom I) y ≤ δ^2 →
      orderNorm μ r b.output ≤
        expansion (Module.finrank ℝ (Space I)) r C δ * orderNorm μ r g +
        K r * total μ (r-1) g ∧
      orderNorm μ r (b.corrected y) ≤
        (1+C*δ^2) * orderNorm μ r b.output + K r * (orderNorm μ r y + total μ (r-1) g)

theorem estimates_exist [Nonempty I] : Nonempty (Estimate μ a) := by
  obtain ⟨W,C,hW,hC,h⟩ := real_iteration μ a
  choose! K hK hk using h
  refine ⟨⟨W,C,fun r => max 1 (K r),hW,hC,fun _ => le_max_left _ _,?_⟩⟩
  intro r hr δ η ε g y b hg he hy hs hY
  simpa only [max_eq_right (hK r hr)] using hk r hr b hg he hy hs hY

variable {μ a}
variable {σ : Scale} {β : ℝ} {K : ℕ → ℝ} {g : Jet I → Space I → Space I}

/-- The residual is the displacement of R⁻¹H. Only the estimates for this
part of the iteration are still inputs to the constructor below. -/
structure Residual (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
    (σ : Scale) (β : ℝ) (K : ℕ → ℝ) (g : Jet I → Space I → Space I) : Prop where
  sharp : ∀ i h, q μ σ.s 0 h ≤ β →
    orderNorm μ (σ.s+i) (g h) ≤ (1+K i * σ.δ^2) * q μ σ.s i h
  lower : ∀ i h, q μ σ.s 0 h ≤ β →
    total μ (σ.s+i-1) (g h) ≤ K i * σ.δ^2 * q μ σ.s i h
  qualitative : ∀ i (M : ℝ), 0 ≤ M → ∃ A : ℝ, 0 ≤ A ∧
    ∀ h, q μ σ.s 0 h ≤ β → q μ σ.s i h ≤ M →
      orderNorm μ (σ.s+(i+1)) (g h) ≤ σ.outer * q μ σ.s (i+1) h + A

lemma Residual.all (h : Residual μ σ β K g) (i : ℕ) (v : Jet I) (hv : q μ σ.s 0 v ≤ β) :
    total μ (σ.s+i) (g v) ≤ (1+2*K i*σ.δ^2) * q μ σ.s i v := by
  have e : σ.s+i = σ.s+i-1+1 := by have := σ.order; omega
  have eq : total μ (σ.s+i) (g v) =
      total μ (σ.s+i-1) (g v) + orderNorm μ (σ.s+i) (g v) := by
    unfold total
    rw [Finset.sum_range_succ,← e]
  rw [eq]
  linarith only [h.lower i v hv,h.sharp i v hv]

lemma Residual.budget (h : Residual μ σ β K g) {W : ℝ} (hW : 0 ≤ W) (hK : 0 ≤ K 0)
    (hs : 2*bottom I+1 < σ.s) (hb : W * K 0 * β ≤ 1)
    (v : Jet I) (hv : q μ σ.s 0 v ≤ β) :
    W * total μ (2*bottom I+1) (g v) ≤ σ.δ^2 := by
  apply (mul_le_mul_of_nonneg_left ((total_mono μ (by omega : 2*bottom I+1 ≤ σ.s+0-1)
    (g v)).trans (h.lower 0 v hv)) hW).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (mul_nonneg hK (sq_nonneg σ.δ))) hW).trans
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg σ.δ)]

variable {η ε : Jet I → ℝ} {y : Space I → Space I}

def step (b : ∀ h, Data a σ.δ (η h) (ε h) (g h)) (hy : ContDiff ℝ ∞ y) (hs : WithinOne y)
    (h : Jet I) : Jet I :=
  lift isClosed_closedBall ((b h).corrected_smooth hy) ((b h).corrected_support hs).support

lemma step_eq (b : ∀ h, Data a σ.δ (η h) (ε h) (g h)) (hy : ContDiff ℝ ∞ y)
    (hs : WithinOne y) (h : Jet I) : field (step b hy hs h) = (b h).corrected y := rfl

def Estimate.bounds (z : Estimate μ a) (hn : σ.n = Module.finrank ℝ (Space I))
    (hs : 2*bottom I+1 < σ.s) (hc : z.C ≤ σ.C) (hk : ∀ i, z.K (σ.s+i) ≤ K i)
    (hb : z.W * K 0 * β ≤ 1) (hg : Residual μ σ β K g)
    (b : ∀ h, Data a σ.δ (η h) (ε h) (g h))
    (he : ∀ h, q μ σ.s 0 h ≤ β → ε h ≤ σ.δ^2)
    (hy : ContDiff ℝ ∞ y) (hy' : WithinOne y)
    (hY : z.W * total μ (2*bottom I) y ≤ σ.δ^2) :
    Bounds σ (q μ σ.s) (step b hy hy') where
  K := K
  Y i := orderNorm μ (σ.s+i) y
  G i h := orderNorm μ (σ.s+i) (g h)
  D i h := orderNorm μ (σ.s+i) (b h).output
  L i h := total μ (σ.s+i-1) (g h)
  β := β
  K1 i := (z.hK _).trans (hk i)
  Y0 _ := order_nn ..
  L0 _ _ _ := total_nn ..
  residual := hg.sharp
  lower := hg.lower
  fragment := by
    intro i h hh
    have h₀ := hg.budget (zero_le_one.trans z.hW)
      (zero_le_one.trans ((z.hK _).trans (hk 0))) hs hb h hh
    have hz := (z.valid (σ.s+i) (by omega) (b h) h₀ (he h hh) hy hy' hY).1
    rw [Scale.expand,hn]
    exact hz.trans (add_le_add (mul_le_mul_of_nonneg_right
      (expansion_mono (zero_le_one.trans z.hC) hc σ.hd.le) (order_nn ..))
      (mul_le_mul_of_nonneg_right (hk i) (total_nn ..)))
  compose := by
    intro i h hh
    have h₀ := hg.budget (zero_le_one.trans z.hW)
      (zero_le_one.trans ((z.hK _).trans (hk 0))) hs hb h hh
    have hz := (z.valid (σ.s+i) (by omega) (b h) h₀ (he h hh) hy hy' hY).2
    rw [q_eq,step_eq]
    exact hz.trans (add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _))) (order_nn ..))
      (mul_le_mul_of_nonneg_right (hk i) (add_nonneg (order_nn ..) (total_nn ..))))
  smooth := by
    intro i M hm
    obtain ⟨A,hA,ha⟩ := hg.qualitative i M hm
    have hK := zero_le_one.trans ((z.hK _).trans (hk i))
    refine ⟨max A ((1+2*K i*σ.δ^2)*M),hA.trans (le_max_left _ _),?_⟩
    intro h hh hM
    refine ⟨(ha h hh hM).trans (add_le_add le_rfl (le_max_left _ _)),?_⟩
    rw [show σ.s+(i+1)-1 = σ.s+i by omega]
    exact ((hg.all i h hh).trans
      (mul_le_mul_of_nonneg_left hM (by positivity))).trans (le_max_right _ _)

end HaefligerThurston.Factor.Concrete
