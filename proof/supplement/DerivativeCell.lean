import DerivativeSlide

/-!
# Paths from a disk of basepoints to one vertex

Contract each disk linearly towards its center and append one fixed
path. Only the latter choice depends on connectedness of the base.
-/
noncomputable section
namespace HaefligerThurston.DerivativeLift
open scoped Topology unitInterval
open Cells Metric
variable {Y : Type} [TopologicalSpace Y] {v : Y} {j : ℕ}

def center (j : ℕ) : Cell j := ⟨0,mem_closedBall_self zero_le_one⟩

def shrink (j : ℕ) : C(Cell j × I,Cell j) where
  toFun c := ⟨(1-c.2.val) • c.1.val,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr c.2.property.2)]
    exact mul_le_one₀ (sub_le_self _ c.2.property.1) (norm_nonneg _)
      (mem_closedBall_zero_iff.mp c.1.property))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

lemma shrink_start (x : Cell j) : shrink j (x,0) = x := by
  apply Subtype.ext
  change ((1:ℝ)-0) • x.val = x.val
  rw [sub_zero,one_smul]

lemma shrink_end (x : Cell j) : shrink j (x,1) = center j := by
  apply Subtype.ext
  change ((1:ℝ)-1) • x.val = 0
  rw [sub_self,zero_smul]

def follow (b : C(Cell j,Y)) (x : Cell j) : Path (b x) (b (center j)) where
  toFun t := b (shrink j (x,t))
  continuous_toFun := b.continuous.comp ((shrink j).continuous.comp
    (continuous_const.prodMk continuous_id))
  source' := congrArg b (shrink_start x)
  target' := congrArg b (shrink_end x)

def towards (b : C(Cell j,Y)) (w : Path (b (center j)) v) (x : Cell j) :
    Path (b x) v := (follow b x).trans w

lemma towards_cont (b : C(Cell j,Y)) (w : Path (b (center j)) v) :
    Continuous (fun c : Cell j × I => towards b w c.1 c.2) :=
  Path.trans_continuous_family (follow b)
    (b.continuous.comp (shrink j).continuous) (fun _ => w)
      (w.continuous.comp continuous_snd)

end HaefligerThurston.DerivativeLift
