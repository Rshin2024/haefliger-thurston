import Orbit.ADotLimit
import Orbit.ASignal

/-! The tensor pairing is the finite sum of the scalar ultralimits. -/
noncomputable section
namespace HTOrbit.A
open Filter MeasureTheory
open scoped Topology

variable {d : Shape} {U V W : Probe d}

theorem test_sum (hu : good U) (hv : good V) (n : ℕ) :
    test U V 1 n = ∑ j, ∫ x, comp U j n x * comp V j n x := by
  simp only [test, Pi.one_apply, one_mul, dot]
  exact integral_finsetSum Finset.univ
    (f := fun j x => comp U j n x * comp V j n x)
    (fun j _ => prod_integrable (hu.comp j) (hv.comp j) n)

private theorem test_lim_sum (hu : good U) (hv : good V) :
    Tendsto (test U V 1) uf (𝓝 (∑ j, sdot (comp U j) (comp V j))) := by
  refine (tendsto_finsetSum Finset.univ
    (f := fun j n => ∫ x, comp U j n x * comp V j n x)
    (fun j _ => sdot_lim (hu.comp j) (hv.comp j))).congr ?_
  exact fun n => (test_sum hu hv n).symm

theorem tdot_sum (hu : good U) (hv : good V) :
    tdot U V = ∑ j, sdot (comp U j) (comp V j) :=
  (test_lim_sum hu hv).limUnder_eq

theorem tdot_lim (hu : good U) (hv : good V) :
    Tendsto (test U V 1) uf (𝓝 (tdot U V)) := by
  rw [tdot_sum hu hv]
  exact test_lim_sum hu hv

theorem tdot_add (hu : good U) (hv : good V) (hw : good W) :
    tdot (U + V) W = tdot U W + tdot V W := by
  rw [tdot_sum (hu.add hv) hw, tdot_sum hu hw, tdot_sum hv hw, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => sdot_add (hu.comp j) (hv.comp j) (hw.comp j)

theorem tdot_smul (hu : good U) (hv : good V) (a : ℝ) :
    tdot (a • U) V = a * tdot U V := by
  rw [tdot_sum (hu.smul a) hv, tdot_sum hu hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => sdot_smul (hu.comp j) (hv.comp j) a

theorem tdot_symm (U V : Probe d) : tdot U V = tdot V U := by
  unfold tdot test dot
  simp only [mul_comm (U _ _ _) (V _ _ _)]

theorem tdot_nonneg (hu : good U) : 0 ≤ tdot U U := by
  rw [tdot_sum hu hu]
  exact Finset.sum_nonneg fun j _ => sdot_nonneg (hu.comp j)

theorem tdot_sub (hu : good U) (hv : good V) (hw : good W) :
    tdot (U - V) W = tdot U W - tdot V W := by
  apply eq_sub_iff_add_eq.mpr
  rw [← tdot_add (hu.sub hv) hv hw, sub_add_cancel]

/-- The discriminant proof includes the case of a zero seminorm. -/
theorem tdot_cauchy (hu : good U) (hv : good V) :
    tdot U V ^ 2 ≤ tdot U U * tdot V V := by
  have h (t : ℝ) : 0 ≤ tdot U U * (t * t) + (2 * tdot U V) * t + tdot V V := by
    have ht := tdot_nonneg ((hu.smul t).add hv)
    rw [tdot_add (hu.smul t) hv ((hu.smul t).add hv),
      tdot_smul hu ((hu.smul t).add hv), tdot_symm U (t • U + V),
      tdot_symm V (t • U + V), tdot_add (hu.smul t) hv hu,
      tdot_add (hu.smul t) hv hv, tdot_smul hu hu, tdot_smul hu hv, tdot_symm V U] at ht
    exact ht.trans_eq (by ring)
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

private theorem good_sum_on {ι : Type} {X : ι → Probe d} (h : ∀ i, good (X i))
    (s : Finset ι) : good (∑ i ∈ s, X i) :=
  (goodSpace d).sum_mem fun i _ => h i

theorem good_sum {ι : Type} [Fintype ι] {X : ι → Probe d} (h : ∀ i, good (X i)) :
    good (∑ i, X i) :=
  good_sum_on h Finset.univ

theorem tdot_sum_left {ι : Type} [Fintype ι] {X : ι → Probe d}
    (h : ∀ i, good (X i)) (hv : good V) :
    tdot (∑ i, X i) V = ∑ i, tdot (X i) V := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using tdot_smul (good.zero (d := d)) hv 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, tdot_add (h i) (good_sum_on h s) hv, ih]

end HTOrbit.A
