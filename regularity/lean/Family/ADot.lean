import Family.ADotLimit
import Family.ASignal

/-! The tensor pairing is the finite sum of the scalar ultralimits. -/
noncomputable section
namespace HTFamily.A
open Filter MeasureTheory
open scoped Topology

variable {d : ℕ} {U V W : Probe d}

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

end HTFamily.A
