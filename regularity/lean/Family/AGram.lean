import Family.ADot
import Family.CGroup

/-! Passing the weighted Gram and transport tests to the fixed ultrafilter. -/
noncomputable section
namespace HTFamily.A
open Filter MeasureTheory
open scoped Topology

variable {d : ℕ} {Z : Weight d} {T : Fin 2 → Maps d → Probe d}

theorem read_good (h : Waves Z T) (i : Fin 2) (k : Key d) : good (read T i k) :=
  (h.regular i k.a k.actor).weigh k.weight

theorem sdot_pos (h : Waves Z T) : 0 < sdot Z Z := by
  obtain ⟨c, hc, hp⟩ := h.positive
  refine hc.trans_le (ge_of_tendsto (sdot_lim h.scalar h.scalar) ?_)
  simpa only [pow_two] using hp.filter_mono Nat.hyperfilter_le_atTop

private theorem read_lim (h : Waves Z T) (i j : Fin 2) (k l : Key d) :
    Tendsto (test (T i k.a) (T j l.a) (k.w * l.w)) uf
      (𝓝 (tdot (read T i k) (read T j l))) := by
  refine (tdot_lim (read_good h i k) (read_good h j l)).congr (fun n => ?_)
  simp only [test, read, weigh, Pi.one_apply, one_mul, Pi.mul_apply,
    dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

theorem tdot_gram (h : Waves Z T) (i j : Fin 2) (k l : Key d) :
    tdot (read T i k) (read T j l) = if i = j then sdot (scan Z k) (scan Z l) else 0 := by
  have hg := (h.gram i j k.a l.a _ k.actor l.actor (k.weight.mul l.weight)).mono_left
    Nat.hyperfilter_le_atTop
  have hc := (read_lim h i j k l).sub hg
  simp only [sub_sub_cancel, sub_zero] at hc
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    symm
    unfold sdot
    apply Tendsto.limUnder_eq
    refine hc.congr (fun n => ?_)
    simp only [ite_eq_left hij, scan, corr, Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm]
  · simp only [ite_eq_right hij] at hc ⊢
    exact tendsto_nhds_unique hc tendsto_const_nhds

private theorem observe_lim {a : Maps d} {U : Probe d} {w : Weight d}
    (ha : good (forms a)) (hu : good U) (hw : lip w) :
    Tendsto (observe a U w) uf (𝓝 (tdot (forms a) (weigh w U))) := by
  refine (tdot_lim ha (hu.weigh hw)).congr (fun n => ?_)
  simp only [observe, test, forms, weigh, Pi.one_apply, mul_one,
    dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

theorem rule_of_forms [NeZero d] (h : Waves Z T) (i : Fin 2) (k : Key d)
    {a b : Maps d} (ha : uniformD a) (hb : uniformD b)
    (hA : good (forms a)) (hB : good (forms b)) (hAB : good (forms (a*b))) :
    tdot (forms (a*b)) (read T i k) = tdot (forms b) (read T i k) +
      tdot (forms a) (weigh (shift b k.w) (T i (k.a*b⁻¹))) := by
  have hU := h.regular i k.a k.actor
  have hV := h.regular i _ (k.actor.mul hb.inv)
  have hw : lip (shift b k.w) := k.weight.comp hb.inv
  have t₁ := observe_lim hAB hU k.weight
  have t₂ := observe_lim hB hU k.weight
  have t₃ := observe_lim hA hV hw
  have hz := tendsto_nhds_unique ((t₁.sub t₂).sub t₃)
    ((h.rule i k.a k.w a b k.actor k.weight ha hb).mono_left Nat.hyperfilter_le_atTop)
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hz)).trans (add_comm _ _)

end HTFamily.A
