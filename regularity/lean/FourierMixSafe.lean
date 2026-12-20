import FourierMixPoint
/-!
# The common deck chart for all words up to a fixed depth

A logarithmic estimate for first derivatives bounds both displacement
and derivative of a bounded product. The low allowance is chosen before
the time and frequency scale.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k j K M i : ℕ}
  {s : Schedule ι H n} {U : Set (Lifts ι)} {g : Lifts ι}
  {p : Bootstrap.Parameters} {X : Bootstrap.Tower p}

def Safe (s : Schedule ι H n) (U : Set (Lifts ι)) (k K : ℕ) :=
  ∀ g, Word s U k K g → torusGauge g 1 ≤ 1/4

lemma Safe.mono (u : Safe s U k K) (e : j≤k) (a : M≤K) : Safe s U j M :=
  fun _ h => u _ (h.mono e a)

lemma Safe.small (u : Safe s U k K) (a : Word s U k K g) : SmallLift g :=
  fun x => ((Tame.size g 1 x).value).trans (u g a)

lemma safe (h : ∀ g, Letter s U k g → torusGauge g 1 ≤ chart (2*K)) : Safe s U k K := by
  rintro _ ⟨w,hw,hf,rfl⟩
  have he := (total_low w (fun g hg => h _ (hf _ hg))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (chart_pos _).le)
  have hm := (first_product w).trans (exp_le_exp.mpr he)
  have hq := chart_pay (2*K)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,two_mul,exp_add] at hq
  have ht := exp_pos ((K:ℝ)*chart (2*K))
  nlinarith

def cost (ι : Type) [Fintype ι] [DecidableEq ι] (n k K : ℕ) :=
  Fourier.exponent ι n ^ k + (Fintype.card ι+1) +
    ⌈derivativeCost ι (n+2) 1 / chart (2*K)⌉₊ + Fourier.exponent ι n ^ (k+1)

lemma safe_clock (h : s.t*s.R^cost ι n k K ≤ 1) :
    s.Live k ∧ s.flowBound k 1 ≤ chart (2*K) := by
  let d := derivativeCost ι (n+2) 1 / chart (2*K)
  have hd := chart_pos (2*K)
  have hr : 2≤s.R := s.limits.large
  have he : d ≤ s.R^⌈d⌉₊ := (Nat.le_ceil d).trans (le_trans
    (by exact_mod_cast (Nat.lt_two_pow_self (n:=⌈d⌉₊)).le : (⌈d⌉₊:ℝ) ≤ (2:ℝ)^⌈d⌉₊)
    (pow_le_pow_left₀ (by norm_num) hr _))
  have eh : derivativeCost ι (n+2) 1 ≤ s.R^⌈d⌉₊ * chart (2*K) := (div_le_iff₀ hd).mp he
  have h₀ := s.pos
  have hh := H.property
  have hb := s.nn k
  have a := cost_nn ι (n+2) 1
  constructor
  · exact Upgrade.relax (s:=s) (Nat.le_add_left _ _) h
  have hu := Upgrade.relax (s:=s) (Nat.le_add_right _ _) h
  apply le_trans _ ((mul_le_mul_of_nonneg_right hu hd.le).trans_eq (one_mul _))
  unfold Schedule.flowBound
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right eh h₀.le) hb)
    (pow_le_pow_left₀ (zero_le_one.trans hh) s.limits.allowance _)
    (by positivity) (by positivity)).trans
  change _ ≤ s.t*s.R^(Fourier.exponent ι n^k+(Fintype.card ι+1)+⌈d⌉₊)*chart (2*K)
  rw [pow_add,pow_add,Schedule.bound]
  exact le_of_eq (by ring)

theorem safe_of_raw [Nonempty ι] {c : ℕ→ℝ} (a : Raw X i (2*K) c U)
    (h : s.t*s.R^cost ι n k K ≤ 1) : Safe s U k K := by
  obtain ⟨e,f⟩ := safe_clock h
  apply safe
  rintro g (u|⟨x,hx,rfl⟩)
  · exact a.low g u
  · exact (s.generated_high e hx 1).trans f

end HaefligerThurston.Fourier.Tower.Mix
