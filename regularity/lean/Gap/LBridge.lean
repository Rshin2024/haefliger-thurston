import Gap.LSamples
import Gap.LCoeff
import Gap.LLp
import Gap.LNumeric
import Gap.GUpper

/-!
# From the real Hilbert estimate to the scalar test inequality

Choose a single finite quadrature at the coarse dyadic scale supplied by
the operator estimate. Its error controls both the squared gap and the
Bessel bound, with the same coefficients for every supported input.
-/

noncomputable section
namespace Gap.Local
open MeasureTheory

theorem to_scalar {δ e c : ℝ} {T : Op}
    (he : 0 < e) (hc : 1 ≤ c) (hce : 6/c ≤ e)
    (A : Acts δ T) (h : AConclusion T c) : Nonempty (ScalarData δ e) := by
  obtain ⟨j₀,hj⟩ := h
  have hN : 1 ≤ (2:ℝ)^j₀ := one_le_pow₀ (by norm_num)
  have hN' := zero_lt_one.trans_le hN
  have hε : 0 < min (1/4 : ℝ) (e^2/4) := by positivity
  obtain ⟨s⟩ := samples hN hε
  have estimates (f : ℝ → ℝ) (hf : Continuous f) (hs : SmallInput f) :
      (∫ t, (realAverage A.A f t)^2) ≤
        e^2 * (∫ t, f t ^ 2) + ∑ j, (∫ t, s.coeff j t * f t)^2 ∧
      (∑ j, (∫ t, s.coeff j t * f t)^2) ≤ 2 * (∫ t, f t ^ 2) := by
    obtain ⟨x,hx,hsx⟩ := input hf hs
    rw [(norm_sq (A.value x f hx)).2,(norm_sq hx).2,s.sum hx]
    exact numeric he hc hce (norm_nonneg x) (norm_nonneg (T x))
      (B_nonneg hN' x) (B_le hN' x) (hj x hsx) (s.approx x hsx)
  refine ⟨{
    I := A.I
    fin := A.fin
    ne := A.ne
    A := A.A
    det := A.det
    near := A.near
    J := s.J
    jf := s.fin
    u := s.coeff
    meas := s.meas
    bound := s.bound
    int := ?_
    norm := ?_
    gap := fun f hf hs => (estimates f hf hs).1
    bessel := fun f hf hs => (estimates f hf hs).2
  }⟩
  · intro f hf hs
    obtain ⟨x,hx,_⟩ := input hf hs
    exact (norm_sq (A.value x f hx)).1
  · intro f hf hs
    obtain ⟨x,hx,_⟩ := input hf hs
    rw [(norm_sq (A.value x f hx)).2,(norm_sq hx).2]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.contraction x) 2

end Gap.Local
