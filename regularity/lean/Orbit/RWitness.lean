import Orbit.RTheory
import Orbit.AFlat
import Orbit.AUnique
import Orbit.CSignal

/-! Flat logarithmic jets pair to zero. The wave at a witness contributes
the Gram density of the identity class in its own color and nowhere else. -/
noncomputable section
namespace HTOrbit.R

open MeasureTheory Filter
open scoped Topology

variable {d : Shape}

private theorem good_axis_signal {s : Weight d} (hs : signal s) (b : Tensor d) :
    good (fun m x => s m x • b) := by
  obtain ⟨hc, C, hC, hb, hsup⟩ := hs
  refine ⟨fun m => (hc m).smul continuous_const, max C (C * ‖b‖),
    hC.trans (le_max_left ..), ?_, ?_⟩
  · intro m x
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hb m x) (norm_nonneg b)).trans (le_max_right ..)
  · intro m x hx
    change s m x • b = 0
    rw [hsup m x ((le_max_left ..).trans_lt hx), zero_smul]

private theorem replace_flat {U : Probe d} {s u : Weight d} {b : Tensor d}
    (hU : good U) (hs : signal s) (hu : signal u)
    (hw : ∀ w : Weight d, lip w → Tendsto (fun m => ∫ x, w m x * u m x) atTop (𝓝 0))
    (hf : flat (U - (fun m x => s m x • b))) (l : Ind d) :
    A.sdot (A.comp U l) u = b l * A.sdot s u := by
  have h0 := A.sdot_weak hu hw (hU.sub (good_axis_signal hs b)) hf l
  have e : A.comp (U - (fun m x => s m x • b)) l = A.comp U l - b l • s := by
    funext m x
    change U m x l - s m x * b l = U m x l - b l * s m x
    rw [mul_comm (s m x)]
  rw [e] at h0
  have h := A.sdot_add ((hU.comp l).sub (hs.smul (b l))) (hs.smul (b l)) hu
  rw [sub_add_cancel, h0, zero_add, A.sdot_smul hs hu] at h
  exact h

variable {G Y : Type} [Group G] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ]

private theorem unique_zero {V : Y → ℝ} (hV : Integrable V μ)
    (h : ∀ W : C(Y,ℝ), (∫ y, V y * W y ∂μ) = 0) :
    ∀ᵐ y ∂μ, V y = 0 := by
  apply A_unique (f := V) (g := fun _ => 0) hV (integrable_zero Y ℝ μ)
  intro W
  simp [h W]

private theorem unique_mark {V : Y → ℝ} (hV : Integrable V μ)
    (w e : C(Y,ℝ)) (c : ℝ)
    (h : ∀ W : C(Y,ℝ), (∫ y, V y * W y ∂μ) =
      c * ∫ y, w y * e y * W y ∂μ) :
    ∀ᵐ y ∂μ, V y = (w y * e y) * c := by
  have hc : Continuous (fun y => (w y * e y) * c) :=
    (w.continuous.mul e.continuous).mul continuous_const
  apply A_unique (f := V) (g := fun y => (w y * e y) * c) hV
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro W
  rw [h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

namespace Values

variable {w : World d G Y μ} {a : G →* Maps d} {T : Theory w a}

omit [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y]
  [IsFiniteMeasure μ] in
private theorem pair_eq (v : Values T) (g : G) (i : Fin d.p) (b : G)
    (l : Ind d) (W : C(Y,ℝ)) :
    (∫ y, v.V g i y b l * W y ∂μ) =
      A.sdot (A.comp (forms (a g)) l) (T.U i b W) :=
  (v.pair g i b l W).limUnder_eq.symm

theorem V_flat (v : Values T) (g : G) (hg : flat (forms (a g))) (i : Fin d.p) (b : G) :
    ∀ᵐ y ∂μ, v.V g i y b = 0 := by
  have h (l : Ind d) : ∀ᵐ y ∂μ, v.V g i y b l = 0 := by
    refine unique_zero (v.integrable g i b l) fun W => ?_
    rw [v.pair_eq]
    exact A.sdot_weak (T.stable i b W) (T.weak i b W) (T.uniform g).good hg l
  filter_upwards [ae_all_iff.mpr h] with y hy
  exact funext hy

variable (v : Values T) (F : Fin d.p → G)
  (hf : ∀ i, flat (forms (a (F i)) - fun m x => T.U i 1 1 m x • axis i))

omit [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y]
  [IsFiniteMeasure μ] in
include hf in
private theorem witness_pair (i j : Fin d.p) (b : G) (l : Ind d) (W : C(Y,ℝ)) :
    (∫ y, v.V (F i) j y b l * W y ∂μ) = axis i l *
    (if i = j then ∫ y, w.weight 1 y * w.tag 1 b y * W y ∂μ else 0) := by
  rw [v.pair_eq, replace_flat (T.uniform (F i)).good (T.stable i 1 1)
    (T.stable j b W) (T.weak j b W) (hf i)]
  congr 1
  simpa only [A.sdot, A.uf, ContinuousMap.one_apply, mul_one] using
    (T.gram i j 1 b 1 W).limUnder_eq

include hf in
private theorem witness_same (i : Fin d.p) (b : G) :
    ∀ᵐ y ∂μ, v.V (F i) i y b = (w.weight 1 y * w.tag 1 b y) • axis i := by
  have h (l : Ind d) :
      ∀ᵐ y ∂μ, v.V (F i) i y b l = (w.weight 1 y * w.tag 1 b y) * axis i l := by
    refine unique_mark (v.integrable (F i) i b l) (w.weight 1) (w.tag 1 b)
      (axis i l) fun W => ?_
    simpa only [ite_true] using v.witness_pair F hf i i b l W
  filter_upwards [ae_all_iff.mpr h] with y hy
  exact funext hy

include hf in
private theorem witness_other (i j : Fin d.p) (b : G) (hij : i ≠ j) :
    ∀ᵐ y ∂μ, v.V (F i) j y b = 0 := by
  have h (l : Ind d) : ∀ᵐ y ∂μ, v.V (F i) j y b l = 0 := by
    refine unique_zero (v.integrable (F i) j b l) fun W => ?_
    simpa only [hij, ite_false, mul_zero] using v.witness_pair F hf i j b l W
  filter_upwards [ae_all_iff.mpr h] with y hy
  exact funext hy

include hf in
theorem hit (i j : Fin d.p) (b : G) :
    ∀ᵐ y ∂μ, i = j → w.tie y b 1 → v.V (F i) j y b = w.weight 1 y • axis i := by
  filter_upwards [v.witness_same F hf i b, w.tag_eq 1 b, w.tie_equiv] with y hy ht he
  rintro rfl h
  rw [hy, ht.1 (he.symm h), mul_one]

include hf in
theorem miss (i j : Fin d.p) (b : G) :
    ∀ᵐ y ∂μ, ¬ (i = j ∧ w.tie y b 1) → v.V (F i) j y b = 0 := by
  by_cases hij : i = j
  · subst j
    filter_upwards [v.witness_same F hf i b, w.tag_eq 1 b, w.tie_equiv] with y hy ht he
    intro h
    rw [hy, ht.2 (fun e => h ⟨rfl, he.symm e⟩), mul_zero, zero_smul]
  · filter_upwards [v.witness_other F hf i j b hij] with y hy _
    exact hy

end Values

end HTOrbit.R
