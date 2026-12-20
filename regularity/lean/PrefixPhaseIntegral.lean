import PrefixPhaseAdjoint
/-!
# Nonstationary phase by d integrations on the torus

This handles a single scalar component. The price in the derivative
scale is exactly H^d and the power of the low bound A is 7d.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Smooth Evaluation
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Frame ι}
    {f : Fun ι} {W p : ι → Fun ι} {ψ : Space ι → ℂ}
    {H A B C R : ℝ} {r : ℕ}
    (μ : Measure (Space ι)) [μ.IsAddHaarMeasure]

lemma transfer (hw : wave b p ψ R) (hu : ∀ i, Per b (W i))
    (he : ∑ i, W i * p i = 1) (hf : Per b f) :
    Complex.I * R * pair μ b ψ f = -pair μ b ψ (adj W f) := by
  let u := fun i x => value x (W i*f) • fderiv ℝ ψ x (unit i)
  let v := fun i x => value x (d i (W i*f)) • ψ x
  have h1 (i : ι) : Continuous (u i) := (Smooth.smooth (W i*f)).continuous.smul
    ((hw.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=unit i)))
  have h2 (i : ι) : Continuous (v i) := (Smooth.smooth (d i (W i*f))).continuous.smul hw.1.continuous
  have e1 : (fun x => Complex.I * R * (value x f • ψ x)) = fun x => ∑ i, u i x := by
    funext x
    have e := congrArg (value x) he
    rw [map_sum,map_one] at e
    calc
      _ = (∑ i, value x (W i * p i)) • (Complex.I * R * (value x f • ψ x)) := by
        rw [e,one_smul]
      _ = _ := by
        rw [Finset.sum_smul]
        apply Finset.sum_congr rfl; intro i _
        unfold u
        rw [hw.2.2.2 x i,map_mul,map_mul,←smul_mul_assoc]
        simp only [Complex.real_smul,Complex.ofReal_mul]
        ring
  have e2 : (fun x => value x (adj W f) • ψ x) = fun x => ∑ i, v i x := by
    funext x
    rw [adj,map_sum,Finset.sum_smul]
  rw [pair,pair,←integral_const_mul,e1,e2,
    integral_finsetSum _ (fun i _ => on_tile μ b (h1 i)),
    integral_finsetSum _ (fun i _ => on_tile μ b (h2 i)),←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by_parts μ ((hu i).mul hf) hw.1 hw.2.1 i

lemma iterate_transfer (hw : wave b p ψ R) (hu : ∀ i, Per b (W i))
    (he : ∑ i, W i * p i = 1) (hf : Per b f) (r : ℕ) :
    |R|^r * ‖pair μ b ψ f‖ = ‖pair μ b ψ ((adj W)^[r] f)‖ := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    have k := congrArg norm (transfer μ hw hu he hf)
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg] at k
    rw [Function.iterate_succ_apply,pow_succ,mul_assoc,k,ih (adj_per hu hf)]

def constant (ι : Type) [Fintype ι] (r : ℕ) :=
  (Fintype.card ι * 2^r * price ι r)^r

omit [DecidableEq ι] in
lemma price_nn (ι : Type) [Fintype ι] (r : ℕ) : 0 ≤ price ι r := by
  have h := qprice_ge (K:=cost ι r) (by unfold cost;positivity) r r
  have h0 : 0 ≤ qprice (cost ι r) r r := by linarith
  unfold price; positivity

theorem nonstationary (hw : wave b p ψ R) (hu : ∀ i, Per b (p i)) (hf : Per b f)
    (hH : 1 ≤ H) (hA : 1 ≤ A)
    (hp : ∀ i, All H r 0 A (p i))
    (hs : ∀ x, (4*A^2)⁻¹ ≤ value x (square p))
    (hb : All H r 0 B f) :
    |R|^r * ‖pair μ b ψ f‖ ≤
      constant ι r * A^(7*r) * H^r * B * μ.real (tile b) := by
  have hn : Nonzero p := fun x => (lt_of_lt_of_le (by positivity) (hs x)).ne'
  let W := direction p hn
  rw [iterate_transfer μ hw (direction_per hn hu) (normalized p hn) hf,pair]
  apply norm_setIntegral_le_of_norm_le_const (ZSpan.fundamentalDomain_isBounded b).measure_lt_top
  intro x _
  rw [norm_smul,Real.norm_eq_abs,hw.2.2.1 x,mul_one]
  have hq := price_nn ι r
  have e := iterated_bound (hH.trans (scale_le hA hH))
    (show 0 ≤ price ι r * A^3 by positivity) le_rfl
    (fun i => direction_bound hn hA hH (fun j => hp j x) (hs x) i)
    (expand (hb x) (by positivity) (scale_le hA hH))
  apply e.trans
  unfold stepPrice constant
  rw [pow_mul,←mul_pow,←mul_pow]
  exact le_of_eq (by congr 2; ring)

end HaefligerThurston.Prefix.Phase
