import FourierTowerRaw
/-!
# Uniform estimates on all bounded raw subwords

Only the one-letter hypotheses are required. The derivative and
tail bounds apply to arbitrary products up to the chosen length.
The cost at order r is fixed before running the adaptive search.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Bootstrap.Parameters}
  {X : Bootstrap.Tower p} {i u K : ℕ} {g : Lifts ι} {F : Torus.Field ι}
  {c : ℕ → ℝ} {U : Set (Lifts ι)}

def chart (K : ℕ) := log (3/2) / (K+1:ℝ)

lemma chart_pos (K : ℕ) : 0 < chart K := div_pos (log_pos (by norm_num)) (by positivity)

lemma chart_pay (K : ℕ) : exp (K*chart K) ≤ 3/2 := by
  apply (le_log_iff_exp_le (by norm_num : (0:ℝ)<3/2)).mp
  have h : ((K:ℝ)+1)*chart K = log (3/2) := mul_div_cancel₀ _ (by positivity : (K:ℝ)+1 ≠ 0)
  linarith [chart_pos K]

def fees (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℕ) (c : ℕ→ℝ) (r : ℕ) :=
  Cut.tax ι r * (1+Tame.fee (r-1) (chart K) K * c r)

lemma fees_nn (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℕ) (hc : ∀ r, 0≤c r) (r : ℕ) :
    0 ≤ fees ι K c r :=
  mul_nonneg (Cut.tax_nn _ _) (add_nonneg zero_le_one
    (mul_nonneg (Tame.fee_nn (chart_pos _).le _ _) (hc _)))

structure Raw (X : Bootstrap.Tower p) (i K : ℕ) (c : ℕ → ℝ) (U : Set (Lifts ι)) : Prop where
  nonneg : ∀ r, 0≤c r
  reserved : ∀ r, p.r₀≤r → fees ι K c r ≤ X.c r
  low : ∀ g ∈ U, torusGauge g 1 ≤ chart K
  high : ∀ g ∈ U, ∀ r, p.r₀≤r → torusGauge g r ≤ c r * rawBase X i r

omit [DecidableEq ι] in
lemma total_low {a : ℝ} (w : List (Lifts ι)) (h : ∀ g ∈ w, torusGauge g 1 ≤ a) :
    total 1 w ≤ w.length * a := by
  induction w with
  | nil => simp [total]
  | cons g w ih =>
    rw [total_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add (ih (fun x hx => h _ (List.mem_cons_of_mem g hx))) (h g (List.mem_cons_self ..))

namespace Raw
variable (a : Raw X i K c U) {w : List (Lifts ι)}
  (hw : ∀ g ∈ w, g ∈ U) (hk : w.length ≤ K)
include a hw hk

lemma small : torusGauge w.prod 1 ≤ 1/2 := by
  have e := (total_low w (fun g h => a.low _ (hw _ h))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (chart_pos K).le)
  have hh := (first_product w).trans ((exp_le_exp.mpr e).trans (chart_pay K))
  linarith

lemma bound {r : ℕ} (hr : p.r₀≤r) :
    torusGauge w.prod r ≤ Tame.fee (r-1) (chart K) K * c r * rawBase X i r := by
  have hp := p.orderLarge
  have ha := mul_nonneg (a.nonneg r) (zero_le_one.trans (base_one X i r))
  have e : r-1+1=r := by omega
  have h := Tame.word (n:=r-1) (chart_pos K) ha w
    (fun g h => ⟨a.low _ (hw _ h),by rw [e];exact a.high _ (hw _ h) _ hr⟩) hk
  rwa [e,←mul_assoc] at h

lemma priced (ok : X.Ready i) : Priced X i w.prod := by
  let r := X.order i
  have hr : p.r₀≤r := ok.selected.2.1
  have h := a.bound hw hk hr
  apply le_trans _ (mul_le_mul_of_nonneg_right (a.reserved r hr)
    (zero_le_one.trans (base_one X i r)))
  rw [fees,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Cut.tax_nn _ _)
  rw [add_mul,one_mul]
  exact add_le_add (base_one _ _ _) h

theorem tail (ok : X.Ready i) (h : Cut.offset ι u ≤ p.s) :
    Rapid.Size (AffinePlot.Sheets.displacement w.prod -
      select (X.L i:ℝ) (AffinePlot.Sheets.displacement w.prod)) u (accuracy X i) :=
  ordinary ok h (a.priced hw hk ok)

theorem transport [Nonempty ι] (ok : X.Ready i) (h : Cut.offset ι u ≤ p.s)
    {L T M : ℝ} (hl : (X.L i:ℝ) ≤ L) (ht : 2*2*euclid ι L ≤ T)
    (hf : Cube L F) (hm : Small M F) :
    Rapid.Size (Torus.forward (asLift w.prod) F-select (2*T) (Torus.forward (asLift w.prod) F))
      u (accuracy X i*M) :=
  nonstationary ok h (a.priced hw hk ok) (a.small hw hk) hl ht hf hm

end Raw
end HaefligerThurston.Fourier.Tower
