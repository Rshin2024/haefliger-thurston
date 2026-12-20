import Pair.RModel
import Pair.AFlat
import Pair.AUnique
import Pair.CSignal

/-! A witness pairs with the identity class in its own color. The direction
is a continuous test on the frequency coordinate of the product space. -/
noncomputable section
namespace HTPair.R

open MeasureTheory Filter
open scoped Topology

variable {d : Shape}

private theorem good_coordinates {U : Probe d} (hu : ∀ j, signal (A.comp U j)) : good U := by
  choose C hC hb hs using fun j => (hu j).2
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  have hle (j : Ind d) : C j ≤ max 1 B :=
    (hB (Set.mem_range_self j)).trans (le_max_right ..)
  refine ⟨fun m => continuous_pi fun j => (hu j).1 m, max 1 B, le_max_left .., ?_, ?_⟩
  · intro m x
    refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_left ..))).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact (hb j m x).trans (hle j)
  · intro m x hx
    exact funext fun j => hs j m x ((hle j).trans_lt hx)

private theorem replace_flat {U V : Probe d} {u : Weight d}
    (hU : good U) (hV : good V) (hu : signal u)
    (hw : ∀ w : Weight d, lip w → Tendsto (fun m => ∫ x, w m x * u m x) atTop (𝓝 0))
    (hf : flat (U - V)) (l : Ind d) :
    A.sdot (A.comp U l) u = A.sdot (A.comp V l) u := by
  have h0 : A.sdot (A.comp U l - A.comp V l) u = 0 :=
    A.sdot_weak hu hw (hU.sub hV) hf l
  have h := A.sdot_add ((hU.comp l).sub (hV.comp l)) (hV.comp l) hu
  rw [sub_add_cancel, h0, zero_add] at h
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
    (w e c : C(Y,ℝ))
    (h : ∀ W : C(Y,ℝ), (∫ y, V y * W y ∂μ) =
      ∫ y, w y * e y * c y * W y ∂μ) :
    ∀ᵐ y ∂μ, V y = w y * e y * c y := by
  have hc : Continuous (fun y => w y * e y * c y) :=
    (w.continuous.mul e.continuous).mul c.continuous
  exact A_unique (f := V) (g := fun y => w y * e y * c y) hV
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h

namespace Values

variable {w : World d G Y μ} {a : G →* Maps d}

section General
variable {T : Theory w a}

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

end General

variable {T : Theory w.prod a} (v : Values T) (F : Fin d.p → G)
  (hf : ∀ i, flat (forms (a (F i)) - model T i))

omit [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] in
private theorem model_good (T : Theory w.prod a) (i : Fin d.p) : good (model T i) :=
  good_coordinates fun l => T.stable i 1 (direction d Y l)

omit [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] in
include hf in
private theorem witness_pair (i j : Fin d.p) (b : G) (l : Ind d) (W : C(Y × Freq d,ℝ)) :
    (∫ x, v.V (F i) j x b l * W x ∂μ.prod (law d)) =
      (if i = j then ∫ x, w.prod.weight 1 x * w.prod.tag 1 b x *
        direction d Y l x * W x ∂μ.prod (law d) else 0) := by
  rw [v.pair_eq, replace_flat (T.uniform (F i)).good (model_good T i)
    (T.stable j b W) (T.weak j b W) (hf i)]
  exact (T.gram i j 1 b (direction d Y l) W).limUnder_eq

include hf in
private theorem witness_same (i : Fin d.p) (b : G) :
    ∀ᵐ x ∂μ.prod (law d), v.V (F i) i x b =
      (w.prod.weight 1 x * w.prod.tag 1 b x) • power (unit d x.2) := by
  have h (l : Ind d) :
      ∀ᵐ x ∂μ.prod (law d), v.V (F i) i x b l =
        w.prod.weight 1 x * w.prod.tag 1 b x * direction d Y l x := by
    refine unique_mark (v.integrable (F i) i b l) (w.prod.weight 1) (w.prod.tag 1 b)
      (direction d Y l) fun W => ?_
    simpa only [ite_true] using v.witness_pair F hf i i b l W
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact funext hx

include hf in
private theorem witness_other (i j : Fin d.p) (b : G) (hij : i ≠ j) :
    ∀ᵐ x ∂μ.prod (law d), v.V (F i) j x b = 0 := by
  have h (l : Ind d) : ∀ᵐ x ∂μ.prod (law d), v.V (F i) j x b l = 0 := by
    refine unique_zero (v.integrable (F i) j b l) fun W => ?_
    simpa only [hij, ite_false] using v.witness_pair F hf i j b l W
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact funext hx

include hf in
theorem hit (i j : Fin d.p) (b : G) :
    ∀ᵐ x ∂μ.prod (law d), i = j → w.tie x.1 b 1 →
      v.V (F i) j x b = w.weight 1 x.1 • power (unit d x.2) := by
  filter_upwards [v.witness_same F hf i b, w.prod.tag_eq 1 b, w.prod.tie_equiv] with x hx ht he
  rintro rfl h
  rw [hx, ht.1 (he.symm h), mul_one]
  rfl

include hf in
theorem miss (i j : Fin d.p) (b : G) :
    ∀ᵐ x ∂μ.prod (law d), ¬ (i = j ∧ w.tie x.1 b 1) → v.V (F i) j x b = 0 := by
  by_cases hij : i = j
  · subst j
    filter_upwards [v.witness_same F hf i b, w.prod.tag_eq 1 b, w.prod.tie_equiv] with x hx ht he
    intro h
    rw [hx, ht.2 (fun e => h ⟨rfl, he.symm e⟩), mul_zero, zero_smul]
  · filter_upwards [v.witness_other F hf i j b hij] with x hx _
    exact hx

end Values
end HTPair.R
