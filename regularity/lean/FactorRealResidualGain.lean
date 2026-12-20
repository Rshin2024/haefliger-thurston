import FactorRealResidualEval

/-!
# Sharp top and lower-order gain for the actual residual

The argument uses only one more derivative of the low word. Its δ⁻²
cost is multiplied by the δ⁴ upper bound on the low displacement.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I] {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {s : ℕ} {L : ℕ → ℝ} {δ β : ℝ} {h : Jet I}

lemma gain_arithmetic {δ A P Q X Y Z q : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A) (ha' : A ≤ δ^4)
    (hA : A ≤ Z*q) (hP : P ≤ X / δ^2 * q) (hQ : Q ≤ Y*q) (h₀ : 0 ≤ Q) :
    δ^4 * P + A*Q + A*δ^4 ≤ (X+Y+Z)*δ^2*q := by
  have h : δ^4 ≤ δ^2 := pow_le_pow_of_le_one hd.le hd' (by decide)
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hP (pow_nonneg hd.le _))
    (mul_le_mul (ha'.trans h) hQ h₀ (sq_nonneg _)))
    (mul_le_mul hA h (pow_nonneg hd.le _) (ha.trans hA))).trans
  exact le_of_eq (by field_simp)

namespace Input
variable (z : Input μ s L)

lemma from_base (i : ℕ) (h : Jet I) : q μ s 0 h ≤ z.P i * q μ s i h := by
  apply le_trans _ (z.major i h)
  rw [q_eq]
  exact order_le_total μ (by omega) _

variable [Nonempty I]

theorem difference (i k : ℕ) (hk : 3 < k) (hk' : k ≤ s+i) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {δ β : ℝ}, z.Small δ β → ∀ w : Approx μ s δ β L,
      ∀ h ∈ onBall μ s β,
      orderNorm μ k (displacement (w.R h) ∘ asHomeo (w.G h) - displacement (w.R h)) ≤
        D * δ^2 * q μ s i h := by
  obtain ⟨C,hC,hc⟩ := difference_asymmetric μ hk
  let Z := z.c.W * L 0 * z.P i
  have hw := zero_le_one.trans z.c.hW
  have hl := zero_le_one.trans (z.hL 0)
  have hp := zero_le_one.trans (z.hP i)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have h₀ := zero_le_one.trans (z.Z_one i)
  have h₁ := zero_le_one.trans (z.hL i)
  have hC' := zero_le_one.trans hC
  refine ⟨C*(L i + z.Z i + Z),by positivity,?_⟩
  intro δ β H w h hh
  let A := z.c.W * mass μ (core I) (w.R h)
  have ha : 0 ≤ A := mul_nonneg hw (mass_nn ..)
  have ha' : A ≤ δ^4 := H.raw_cap w hh
  have hA : A ≤ Z * q μ s i h := by
    have e : mass μ (core I) (w.R h) ≤ L 0 * q μ s 0 h :=
      (mass_mono μ (by have := z.high; omega) _).trans (w.high 0 h hh)
    have hh' := mul_le_mul_of_nonneg_left (z.from_base i h) hl
    unfold Z
    rw [mul_assoc (z.c.W * L 0),mul_assoc]
    exact mul_le_mul_of_nonneg_left (e.trans hh') hw
  have hd := H.pos
  have hu : δ ≤ 1 := H.upper.trans (by norm_num)
  have hc' := hc (H.G_map w hh) (H.G_tight w hh) (displacement_smooth _) (H.raw_tight w hh)
    (by positivity : 0 < δ^4) (pow_le_one₀ hd.le hu) (z.c.low _ (H.raw_tight w hh))
    ((z.c.low _ (H.G_tight w hh)).mono (H.G_cap w hh))
  apply hc'.trans
  rw [mul_assoc C,mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC'
  exact gain_arithmetic hd hu ha ha' hA
    ((mass_mono μ (Nat.succ_le_succ hk') _).trans (w.extra i h hh))
    ((mass_mono μ hk' _).trans (H.G_order w hh i)) (mass_nn ..)

theorem quantitative (i : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {δ β : ℝ}, z.Small δ β → ∀ w : Approx μ s δ β L,
      ∀ h ∈ onBall μ s β,
        orderNorm μ (s+i) (w.residual h) ≤ (1+K*δ^2) * q μ s i h ∧
        total μ (s+i-1) (w.residual h) ≤ K * δ^2 * q μ s i h := by
  have hs := z.high
  have h₀ : 3 < s+i-1 := by unfold core bottom at hs; omega
  obtain ⟨D,hD,hd⟩ := z.difference i (s+i) (by omega) le_rfl
  obtain ⟨E,hE,he⟩ := z.difference i (s+i-1) h₀ (by omega)
  obtain ⟨P,hP,hp⟩ := disk_total μ (s+i-1)
  let K := max 1 (max (L i + D) (P*(L i + E)))
  have h₁ : L i + D ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : P * (L i + E) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,le_max_left _ _,?_⟩
  intro δ β H w h hh
  have hn := apply_nonneg (q μ s i) h
  have hq : 0 ≤ δ^2 * q μ s i h := mul_nonneg (sq_nonneg _) hn
  constructor
  · apply (H.residual_order w hh _).trans
    apply (add_le_add (w.sharp i h hh) (hd H w h hh)).trans
    linarith only [mul_le_mul_of_nonneg_right h₁ hq]
  · have hi : total μ (s+i-1) (w.residual h) ≤ P * orderNorm μ (s+i-1) (w.residual h) := by
      rw [w.residual_on hh]
      exact hp _
    have hj : orderNorm μ (s+i-1) (w.residual h) ≤ (L i + E) * δ^2 * q μ s i h := by
      apply (H.residual_order w hh _).trans
      exact (add_le_add (w.lower i h hh) (he H w h hh)).trans_eq (by ring)
    apply hi.trans
    linarith only [mul_le_mul_of_nonneg_left hj (zero_le_one.trans hP),
      mul_le_mul_of_nonneg_right h₂ hq]

end Input
end HaefligerThurston.Factor.Concrete
