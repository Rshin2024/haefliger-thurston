import FourierTowerWords
import WallOneContraction
/-!
# The actual adaptive hypotheses for the full one-step contraction

The input includes only the low displacement, common symmetry and
ordinary high estimates on a bounded raw subword. The approximation
at order 2N is supplied by the chosen Fourier cutoff.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets Real
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Bootstrap.Parameters} {X : Bootstrap.Tower p}
  {i n k l K N : ℕ} {g : Lifts ι} {c : ℕ → ℝ} {U : Set (Lifts ι)} {θ : ℝ}

def radius (X : Bootstrap.Tower p) (i : ℕ) : Radius := ⟨X.H i,X.H_ge i⟩

def allowance (X : Bootstrap.Tower p) (i : ℕ) (θ : ℝ) := exp (θ*X.T i)

lemma allowance_two (X : Bootstrap.Tower p) (i : ℕ) (e : p.ε≤θ) :
    2 ≤ allowance X i θ := by
  have h := X.cheap.trans (mul_le_mul e (X.time_mono (Nat.zero_le i)) (X.time_pos _).le
    (p.εpos.le.trans e))
  exact (by linarith : (2:ℝ) ≤ θ*X.T i+1).trans (add_one_le_exp _)

lemma radius_allowance (ok : X.Ready i) (e : p.ε≤θ) :
    (radius X i).val ≤ allowance X i θ :=
  (log_le_iff_le_exp (zero_lt_one.trans_le (X.H_ge i))).mp
    (ok.radius.trans (mul_le_mul_of_nonneg_right e (X.time_pos i).le))

def schedule (n : ℕ) (ok : X.Ready i) (e : p.ε≤θ) (S : Set (Space ι)) :
    Schedule ι (radius X i) n where
  t := scale X i
  R := allowance X i θ
  h := X.L i
  sym := S
  limits := ⟨scale_pos _ _,scale_one _ _,X.L_ge _,
    (le_mul_of_one_le_left (Nat.cast_nonneg _) p.Fge).trans (Nat.le_ceil _),
    radius_allowance ok e,allowance_two _ _ e⟩

lemma paid_clock (X : Bootstrap.Tower p) (i : ℕ) {d : ℕ} (hd : θ*d ≤ 1) :
    scale X i * allowance X i θ ^ d ≤ 1 := by
  rw [scale,allowance,←exp_nat_mul,←exp_add,exp_le_one_iff]
  linarith [mul_le_mul_of_nonneg_right hd (X.time_pos i).le]

lemma tax_one (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (r : ℕ) :
    1 ≤ Cut.tax ι r := by
  have hd : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact (one_le_mul_of_one_le_of_one_le hd
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (Cut.price_nn _ _)))

namespace Raw
variable (a : Raw X i K c U) {w : List (Lifts ι)}
  (hw : ∀ g ∈ w, g ∈ U) (hk : w.length ≤ K)
include a hw hk

lemma high_upper {r : ℕ} (hr : p.r₀≤r) :
    torusGauge w.prod r ≤ X.upper i r := by
  have hc := a.nonneg r
  have he := Tame.fee_nn (chart_pos K).le (r-1) K
  have hf : Tame.fee (r-1) (chart K) K*c r ≤ X.c r :=
    ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (tax_one ι r))).trans (a.reserved r hr)
  apply (a.bound hw hk hr).trans
  rw [Bootstrap.Tower.upper,mul_assoc (X.c r)]
  exact mul_le_mul hf (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (exp_pos _).le) (zero_le_one.trans (base_one X i r)) (X.cnn _)

lemma low_order (ok : X.Ready i) (e : p.ε≤θ)
    (hn : Need 0 (-θ) p.gross n (p.r₀-1))
    (ht : Paid 0 (-θ) (X.T i) (p.r₀-1)) :
    torusGauge w.prod (n+1) ≤ allowance X i θ := by
  have hx := p.orderLarge
  have h₁ : torusGauge w.prod 1 ≤ exp (-(0:ℝ)*X.T i) := by
    rw [neg_zero,zero_mul,exp_zero];exact (a.small hw hk).trans (by norm_num)
  have hh := (a.high_upper hw hk le_rfl).trans
    (X.upper_of_good ok.base (X.roundBase.trans (X.time_mono (Nat.zero_le i))))
  have he : p.r₀-1+1=p.r₀ := by omega
  have h₂ : torusGauge w.prod (p.r₀-1+1) ≤ exp (p.gross*X.T i) := by rwa [he]
  simpa only [neg_neg,allowance] using
    Tower.low_order (by linarith [p.εpos] : -θ<0) (X.time_pos i).le hn ht h₁ h₂

lemma entry (ok : X.Ready i) (e : p.ε≤θ) (en : p.N = ((N+2:ℕ):ℝ))
    (hs : Cut.offset ι 1 ≤ p.s)
    (hn : Need 0 (-θ) p.gross 1 (p.r₀-1))
    (ht : Paid 0 (-θ) (X.T i) (p.r₀-1))
    (small : Near (scale X i*allowance X i θ) (action w.prod) id)
    {S : Set (Space ι)} (sym : commutes S (action w.prod)) :
    Start.Initial (schedule N ok e S) 1 w.prod := by
  refine ⟨small,?_,a.low_order hw hk ok e hn ht,sym⟩
  have h₀ := a.tail hw hk ok hs
  refine ⟨_,select_cube (zero_le_one.trans (X.L_ge i)) (AffinePlot.Sheets.displacement w.prod),fun x => ?_⟩
  have h := (h₀ x).value
  rw [accuracy_pow en] at h
  exact h.trans (le_mul_of_one_le_right (pow_nonneg (scale_pos _ _).le _)
    (by change 1 ≤ allowance X i θ;linarith [allowance_two X i e]))

end Raw
end HaefligerThurston.Fourier.Tower
