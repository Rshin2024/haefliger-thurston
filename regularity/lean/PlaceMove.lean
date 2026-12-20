import PlacePulse
import AffinePlotCore

/-!
# Arbitrary positive steps in the reciprocal coordinate

One compact isotopy realizes each requested nonnegative address
increment. Its inverse realizes the reversed step. The number of
elementary steps can be held fixed across any bounded interval.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Shifts Set Real Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {c s : ℝ}

lemma timed (hc : c ∈ Icc (0:ℝ) 1) (t : ℝ) : smoothTransition t * c ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) hc.1,mul_le_one₀
    (smoothTransition.le_one _) hc.1 hc.2⟩

def path (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ℝ) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (t : ℝ) := pulse E K (timed hc t)

lemma pulse_joint {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℝ} (K : ℝ) (hf : ContDiff ℝ ∞ f) (h : ∀ p, f p ∈ Icc (0:ℝ) 1) :
    ContDiff ℝ ∞ (fun z : P × (ℝ × E) => pulse E K (h z.1) • z.2) := by
  let u := fun z : P × E => signal K (f z.1) z.2
  have hu : ContDiff ℝ ∞ u :=
    (hf.comp contDiff_fst).mul ((passive E K).contDiff.comp contDiff_snd)
  have hb : ∀ z, u z ∈ Icc (0:ℝ) 1 := fun z => signal_range K (h z.1) _
  let H := fun z : P × (ℝ × E) => ((frame E z.2).1,z.1,(frame E z.2).2)
  have hH : ContDiff ℝ ∞ H :=
    ((frame_smooth E).comp contDiff_snd).fst.prodMk
      (contDiff_fst.prodMk ((frame_smooth E).comp contDiff_snd).snd)
  have hv := (skew_smooth hu hb).comp hH
  exact (frame_back E).comp (hv.fst.prodMk hv.snd.snd)

lemma pulse_parameter (K : ℝ) {d : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (e : c = d) : pulse E K hc = pulse E K hd := by
  subst d
  rfl

lemma pulse_isotopy (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) :
    Isotopy (pulse E K hc) (path E K hc) (|K|+5) := by
  have f : ContDiff ℝ ∞ (AffinePlot.applyFamily (path E K hc)) :=
    pulse_joint K (smoothTransition.contDiff.mul contDiff_const) (timed hc)
  refine ⟨?_,?_,fun t => pulseMap_inside K (timed hc t),f,?_⟩
  · intro t ht
    have e : smoothTransition t * c = 0 := by rw [smoothTransition.zero_of_nonpos ht,zero_mul]
    have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    exact (pulse_parameter (E:=E) K (timed hc t) h₀ e).trans (pulse_zero K h₀)
  · intro t ht
    have e : smoothTransition t * c = c := by rw [smoothTransition.one_of_one_le ht,one_mul]
    exact pulse_parameter (E:=E) K (timed hc t) hc e
  · rw [contDiff_iff_contDiffAt]
    intro q
    exact AffinePlot.inverse_smooth (q:=q) (F:=path E K hc) f.contDiffAt

lemma pulse_power (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) {z : ℝ × E}
    (hx : |z.1| < 1) (hy : ‖z.2‖ ≤ |K|+1) :
    pulse E K hc ^ m • z = (travel (m * (ε*c/2)) z.1,z.2) := by
  induction m with
  | zero => rw [pow_zero,one_smul,Nat.cast_zero,zero_mul,travel_zero]
  | succ m ih =>
    have hp : 0 ≤ ε*c/2 := div_nonneg (mul_nonneg ε_pos.le hc.1) (by norm_num)
    have he : 0 ≤ (m:ℝ) * (ε*c/2) := mul_nonneg (Nat.cast_nonneg _) hp
    rw [pow_succ',mul_smul,ih,pulse_active (z:=(travel (m * (ε*c/2)) z.1,z.2)) K hc (travel_near hx he) hy,
      Nat.cast_succ,add_mul,one_mul,travel_add (abs_lt.mp hx).2 he]

lemma pulses_exist (hs : 0 ≤ s) :
    ∃ (m : ℕ) (c : ℝ), c ∈ Icc (0:ℝ) 1 ∧ m * (ε*c/2) = s := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*s/ε)
  have e := (div_lt_iff₀ ε_pos).mp hm
  have he : 0 < ε := ε_pos
  have hm₀ : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) hm
  exact ⟨m,2*s/(m*ε),⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by rw [one_mul];exact e.le)⟩,by field_simp⟩

theorem mover_exists (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ℝ) (hs : 0 ≤ s) :
    ∃ g : Diff (ℝ × E), (∃ p, Isotopy g p (|K|+5)) ∧
      ∀ z : ℝ × E, |z.1| < 1 → ‖z.2‖ ≤ |K|+1 → g • z = (travel s z.1,z.2) := by
  obtain ⟨m,c,hc,e⟩ := pulses_exist hs
  exact ⟨_,⟨_,(pulse_isotopy (E:=E) K hc).pow m⟩,
    fun z hx hy => by rw [pulse_power K hc m hx hy,e]⟩

end HaefligerThurston.Placement
