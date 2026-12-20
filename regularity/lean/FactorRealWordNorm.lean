import FactorRealWordError

/-!
# All four approximation estimates for the same word

The sharp high-pass coefficient stays one. The lower homogeneous order
uses the one-step gain of the mollifier. The estimate one order higher
costs a single factor δ⁻².
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {s m : ℕ} {F : Frame I m} {δ : ℝ} {h : Jet I}

namespace Plan
variable (z : Plan μ F s)

omit [Nonempty I] in
private lemma two_triangles (u : Disk (Space I)) {p : Space I → Space I}
    (hs : ContDiff ℝ ∞ p) (hk : HasCompactSupport p) (v : Jet I) (r : ℕ) :
    orderNorm μ r (displacement u) ≤ orderNorm μ r p + orderNorm μ r (displacement u - p) ∧
    orderNorm μ r (field v - displacement u) ≤
      orderNorm μ r (field v - p) + orderNorm μ r (displacement u - p) := by
  have hu := displacement_smooth u
  have hc : HasCompactSupport (displacement u) :=
    HasCompactSupport.intro (isCompact_closedBall ..) (disk_support u)
  constructor
  · have he := order_add μ (hu.sub hs) hs (hc.sub hk) hk r
    change orderNorm μ r (p+(displacement u-p)) ≤ _ at he
    rw [add_sub_cancel] at he
    exact he
  · have he := order_sub μ ((field_smooth v).sub hs) (hu.sub hs)
      ((field_unit v).two.compact.sub hk) (hc.sub hk) r
    change orderNorm μ r ((field v-p)-(displacement u-p)) ≤ _ at he
    rw [sub_sub_sub_cancel_right] at he
    exact he

set_option maxHeartbeats 500000 in
theorem word_norms (i : ℕ) :
    ∃ A : ℝ, z.D i ≤ A ∧ ∀ {δ : ℝ}, z.Small δ → ∀ (p : Smoothing μ (freq δ) z.C)
      (h : Jet I), h ∈ onBall μ s (δ^16) →
      let U := word (F.list δ (p.p h))
      mass μ (s+i) U ≤ A * q μ s i h ∧
      mass μ (s+i+1) U ≤ A / δ^2 * q μ s i h ∧
      orderNorm μ (s+i) (field h - displacement U) ≤ (1+A*δ^2) * q μ s i h ∧
      orderNorm μ (s+i-1) (field h - displacement U) ≤ A*δ^2 * q μ s i h := by
  have hs := z.high
  have h₀ : core I ≤ s+i := by omega
  have h₁ : core I ≤ s+i+1 := by omega
  have h₂ : core I ≤ s+i-1 := by omega
  obtain ⟨E,hE,he⟩ := z.word_error i _ h₀
  obtain ⟨D,hD,hd⟩ := z.word_error i _ h₁
  obtain ⟨G,hG,hg⟩ := z.word_error i _ h₂
  obtain ⟨P,hP,hp⟩ := disk_total μ (s+i)
  obtain ⟨R,hR,hr⟩ := disk_total μ (s+i+1)
  let A := max (z.D i) (max (P*(z.D i+E)) (max (R*(z.D i+D)) (max E (2+G))))
  have hp' : P*(z.D i+E) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hr' : R*(z.D i+D) ≤ A :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ha : max E (2+G) ≤ A :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨A,le_max_left _ _,?_⟩
  intro δ H p v hv
  let U := word (F.list δ (p.p v))
  let Q := q μ s i v
  have hn : 0 ≤ Q := apply_nonneg _ _
  have hf := H.freq_pos
  have ht : δ^2 ≤ 1 := pow_le_one₀ H.pos.le H.one
  have hE₀ : orderNorm μ (s+i) (displacement U - p.p v) ≤ E*δ^2*Q := by
    simpa only [pow_zero,one_mul] using
      he H p v hv _ (H.orders p v i (s+i) 0 (by decide) h₀ (by omega))
  have hE₁ : orderNorm μ (s+i+1) (displacement U - p.p v) ≤ D*δ^2*(freq δ*Q) := by
    simpa only [pow_one] using
      hd H p v hv _ (H.orders p v i (s+i+1) 1 le_rfl h₁ le_rfl)
  have hE₂ : orderNorm μ (s+i-1) (displacement U - p.p v) ≤ G*δ^2*Q := by
    simpa only [pow_zero,one_mul] using
      hg H p v hv _ (H.orders p v i (s+i-1) 0 (by decide) h₂ (by omega))
  have hp₀ : orderNorm μ (s+i) (p.p v) ≤ z.D i * Q := by
    simpa only [Nat.add_zero,pow_zero,mul_one] using z.smoothed i 0 (by decide) H.toRange p v
  have hp₁ : orderNorm μ (s+i+1) (p.p v) ≤ z.D i * (freq δ * Q) := by
    simpa only [pow_one,mul_assoc] using z.smoothed i 1 le_rfl H.toRange p v
  have tri := two_triangles (μ:=μ) U (p.smooth v) (p.inner_support H.toRange v).two.compact v
  refine ⟨?_,?_,?_,?_⟩
  · apply (hp U).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hp' hn)
    rw [mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left ((tri _).1.trans (add_le_add hp₀
      (hE₀.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hE ht) hn))))
      (zero_le_one.trans hP)
  · apply (hr U).trans
    rw [div_eq_mul_one_div, mul_assoc A]
    apply le_trans _ (mul_le_mul_of_nonneg_right hr' (mul_nonneg hf.le hn))
    rw [mul_assoc R,add_mul]
    exact mul_le_mul_of_nonneg_left ((tri _).1.trans (add_le_add hp₁
      (hE₁.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD ht)
        (mul_nonneg hf.le hn))))) (zero_le_one.trans hR)
  · have hsharp : orderNorm μ (s+i) (field v - p.p v) ≤ Q := by
      unfold Q; rw [q_eq]; exact p.sharp v _
    apply (tri _).2.trans
    apply (add_le_add hsharp hE₀).trans
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans ha) (sq_nonneg _)) hn)
  · have hlow : orderNorm μ (s+i-1) (field v - p.p v) ≤ 2*δ^2*Q := by
      have x := p.lower v (s+i-1)
      rw [show s+i-1+1 = s+i by omega,Range.lower] at x
      unfold Q; rw [q_eq]; exact x
    apply (tri _).2.trans
    apply (add_le_add hlow hE₂).trans
    exact (show 2*δ^2*Q + G*δ^2*Q = (2+G)*δ^2*Q by ring).le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans ha) (sq_nonneg _)) hn)

end Plan
end HaefligerThurston.Factor.Concrete
