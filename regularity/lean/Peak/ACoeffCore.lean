import Peak.AMetric
import Peak.CGroup

/-! The composition and representative identities hold for the normalized
coefficients even when the corresponding packet has mass zero. -/
noncomputable section
namespace Peak.A

variable {d : Shape} {ι L : Type} [Fintype ι] [Fintype L]
  {f : Fin d.p → Maps d} {A : ι → Maps d} {e : ι}
  {m C : ℝ} {P : Packet d ι L}

theorem coeff_rule (h : TestOK f A e m C P) (ha : ∀ a, uniformD (A a))
    (l : L) {g : Maps d} (hg : uniformD g) (i : Fin d.p) (a : ι) :
    coeff P l (g * A a) i e - coeff P l (A a) i e = coeff P l g i a := by
  have t₁ := tdot_lim (hg.mul (ha a)).good (h.regular i l e)
  have t₂ := tdot_lim (ha a).good (h.regular i l e)
  have t₃ := tdot_lim hg.good (h.regular i l a)
  have hz := tendsto_nhds_unique ((t₁.sub t₂).sub t₃)
    ((h.rule i l a g hg).mono_left Nat.hyperfilter_le_atTop)
  rw [coeff, coeff, coeff, ← sub_div, sub_eq_zero.mp hz]

theorem coeff_tie (h : TestOK f A e m C P) (l : L) {g : Maps d} (hg : uniformD g)
    (i : Fin d.p) {a b : ι} (he : P.rep l a = P.rep l b) :
    coeff P l g i a = coeff P l g i b := by
  have hu := (h.regular i l a).sub (h.regular i l b)
  have hz := tendsto_nhds_unique (tdot_lim hu hu)
    ((h.tie i l a b he).mono_left Nat.hyperfilter_le_atTop)
  have hs := tdot_cauchy hu hg.good
  rw [hz, zero_mul, tdot_sub (h.regular i l a) (h.regular i l b) hg.good] at hs
  have ht := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))
  rw [coeff, coeff, tdot_symm (forms g), tdot_symm (forms g), ht]

end Peak.A
