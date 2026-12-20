import FiniteDirect.Order
import FiniteDirect.FrameInverse
import FiniteDirect.FrameChoose

/-! The extra variables of a weighted coordinate. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front


abbrev Op (n : ℕ) := Model n →L[ℝ] Model n
abbrev Coef (n m : ℕ) := IX m → Op n
abbrev Param (n m : ℕ) := Coef n m × Model n
abbrev Family (n m : ℕ) := IX m → Chart (Model n)

def central (d : FramedCover n m X) (x : X) : Param n m :=
  let A : Coef n m := fun b => (d.w x).val b • ((d.M b x)⁻¹).val
  (A,∑ b, A b (d.v b x))

lemma central_fst (d : FramedCover n m X) (x : X) (b : IX m) :
    (central d x).1 b = (d.w x).val b • ((d.M b x)⁻¹).val := rfl

lemma central_snd (d : FramedCover n m X) (x : X) :
    (central d x).2 = ∑ b, (central d x).1 b (d.v b x) := rfl

lemma coeff_zero (d : FramedCover n m X) (x : X) (b : IX m) (h : (d.w x).val b = 0) :
    (central d x).1 b = 0 := by
  rw [central_fst,h,zero_smul]

lemma central_cont (d : FramedCover n m X) : Continuous (central d) := by
  have hw (b : IX m) : Continuous (fun x => (central d x).1 b) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x ∈ d.U b
    · have hu : ContinuousAt (d.M b) x := (d.cM b).continuousAt ((d.isOpen b).mem_nhds h)
      have c : Continuous (fun x => (d.w x).val b) :=
        (continuous_apply b).comp d.w.continuous.subtype_val
      exact c.continuousAt.smul (Units.continuous_val.continuousAt.comp hu.inv)
    · have hc : x ∈ (closure {z | (d.w z).val b ≠ 0})ᶜ := fun m => h (d.support b m)
      apply (continuousAt_const (y:= (0 : Op n))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with z hz
      exact coeff_zero d z b (Classical.byContradiction fun e => hz (subset_closure e))
  refine (continuous_pi hw).prodMk (continuous_finsetSum _ fun b _ => ?_)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ d.U b
  · exact (hw b).continuousAt.clm_apply ((d.cv b).continuousAt ((d.isOpen b).mem_nhds h))
  · have hc : x ∈ (closure {z | (d.w z).val b ≠ 0})ᶜ := fun m => h (d.support b m)
    apply (continuousAt_const (y:= (0 : Model n))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with z hz
    change (central d z).1 b (d.v b z) = 0
    rw [coeff_zero d z b (Classical.byContradiction fun e => hz (subset_closure e))]
    rfl

def blend (g : Family n m) (p : Param n m) : Param n m :=
  (p.1,∑ b, p.1 b ((g b).map p.2))

lemma blend_smooth (g : Family n m) (p : Param n m)
    (h : ∀ b, p.2 ∈ (g b).map.source) : ContDiffAt ℝ FiniteDirect.order (blend g) p := by
  refine contDiffAt_fst.prodMk (ContDiffAt.sum fun b _ => ?_)
  have ev : ContDiffAt ℝ FiniteDirect.order (fun a : Param n m => a.1 b) p :=
    ((ContinuousLinearMap.proj b : Coef n m →L[ℝ] Op n).contDiff.comp contDiff_fst).contDiffAt
  exact ev.clm_apply (((g b).smooth.contDiffAt ((g b).map.open_source.mem_nhds (h b))).comp p
    contDiffAt_snd)

lemma blend_smooth_near (g : Family n m) (p : Param n m) (h : ∀ b, p.2 ∈ (g b).map.source) :
    ∀ᶠ y in 𝓝 p, ContDiffAt ℝ FiniteDirect.order (blend g) y := by
  have hw : ∀ᶠ y in 𝓝 p, ∀ b, y.2 ∈ (g b).map.source :=
    eventually_all.mpr fun b => continuousAt_snd.eventually
      ((g b).map.open_source.eventually_mem (h b))
  exact hw.mono fun q hq => blend_smooth g q hq

end Front
end FiniteOrderTools.FiniteGerms
