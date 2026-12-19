import FourierMixExpand
/-!
# Sharp high norms of all admissible actors

At every order the input norm on the right has that same order.
The scale term H^r has coefficient depending on the low allowance
with an exponent independent of r.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Radius}
  {n k j K M l i D p m r : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {g : Lifts ι} {θ A : ℝ} {c : ℕ → ℝ}
  {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}

def height (s : Schedule ι H n) (k K r : ℕ) (A : ℝ) :=
  Tame.fee r 3 K*(A+s.flowBound k (r+1))

theorem Word.height (u : Word s U k K g) (e : s.Live k) (a : 0 ≤ A)
    (h : ∀ f ∈ U, torusGauge f 1 ≤ 3 ∧ torusGauge f (r+1) ≤ A) :
    torusGauge g (r+1) ≤ Mix.height s k K r A := by
  obtain ⟨w,hw,hf,rfl⟩ := u
  have hu := s.flowBound_nn k (r+1)
  apply Tame.word (by norm_num) (add_nonneg a hu) w _ hw
  intro f hv
  rcases hf f hv with y|⟨x,hx,rfl⟩
  · exact ⟨(h f y).1,(h f y).2.trans (le_add_of_nonneg_right hu)⟩
  · exact ⟨s.generated_low e hx,(s.generated_high e hx _).trans (le_add_of_nonneg_left a)⟩

omit [Nonempty ι] in
lemma flow_scale (s : Schedule ι H n) (k r : ℕ) :
    s.flowBound k r ≤ derivativeCost ι (n+2) r *
      (s.t*s.R^highExponent ι n k*H.val^r) := by
  have ht := s.pos
  have hr := s.limits.large
  have hh := H.property
  have hc := cost_nn ι (n+2) r
  rw [Schedule.flowBound,Schedule.bound,highExponent,pow_add s.R,pow_add H.val]
  calc
    _ = (derivativeCost ι (n+2) r * s.t * s.R ^ Fourier.exponent ι n ^ k *
          H.val^r) * H.val^Fintype.card ι := by ring
    _ ≤ (derivativeCost ι (n+2) r * s.t * s.R ^ Fourier.exponent ι n ^ k *
          H.val^r) * s.R^Fintype.card ι :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hh) s.limits.allowance _)
        (by positivity)
    _ = _ := by ring

def fee (ι : Type) [Fintype ι] (n K r : ℕ) (A : ℝ) :=
  Tame.fee (r-1) 3 K * (A + derivativeCost ι (n+2) r)

omit [Nonempty ι] [DecidableEq ι] in
lemma fee_nn (ι : Type) [Fintype ι] (n K r : ℕ) (a : 0≤A) : 0≤fee ι n K r A :=
  mul_nonneg (Tame.fee_nn (by norm_num) _ _) (add_nonneg a (cost_nn _ _ _))

omit [DecidableEq ι] [Nonempty ι] in
lemma chart_three (K : ℕ) : chart K ≤ 3 := by
  have e := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
  rw [chart,div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) K]

theorem Word.high (u : Word s U k K g) (e : s.Live k)
    (a : Raw X i M c U) (hr : t.r₀ ≤ r)
    (h : s.t*s.R^highExponent ι n k ≤ 1) :
    torusGauge g r ≤ fee ι n K r (c r) * (rawBase X i r + H.val^r) := by
  have ha := a.nonneg r
  have hb := zero_le_one.trans (base_one X i r)
  have hh := H.property
  have hf := cost_nn ι (n+2) r
  have hp := t.orderLarge
  have he : r-1+1=r := by omega
  have hv := u.height (r:=r-1) e (mul_nonneg ha hb) (fun f hf =>
    ⟨(a.low f hf).trans (chart_three _),by rw [he];exact a.high f hf r hr⟩)
  rw [Mix.height,he] at hv
  apply hv.trans
  rw [fee,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Tame.fee_nn (by norm_num) _ _)
  have hs := (flow_scale s k r).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity) h) hf)
  linarith [mul_nonneg hf hb,show 0≤c r * H.val^r by positivity]

theorem Raw_second (a : Raw X i M c U) (ok : X.Ready i) (e : t.ε≤θ)
    (hm : 1≤M) (hn : Need 0 (-θ) t.gross 1 (t.r₀-1))
    (ht : Paid 0 (-θ) (X.T i) (t.r₀-1)) :
    ∀ f∈U, torusGauge f 1 ≤ 3 ∧ torusGauge f 2 ≤ Tower.allowance X i θ := by
  intro f hf
  refine ⟨(a.low f hf).trans (chart_three _),?_⟩
  simpa using a.low_order (w:=[f]) (by simpa) hm ok e hn ht

end HaefligerThurston.Fourier.Tower.Mix
