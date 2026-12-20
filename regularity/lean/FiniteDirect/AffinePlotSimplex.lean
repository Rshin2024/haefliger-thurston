import FiniteDirect.AffinePlotCore

/-!
# The standard simplex and its ordered affine restrictions
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot
open Rapid Set Filter Topology Metric
open scoped ContDiff

abbrev Param (n : ℕ) := Fin (n+1) → ℝ
def domain (n : ℕ) : Set (Param n) := stdSimplex ℝ (Fin (n+1))
abbrev Point (n : ℕ) := ↥(domain n)
abbrev corner {n : ℕ} (i : Fin (n+1)) : Point n := stdSimplex.vertex i
abbrev last (n : ℕ) : Point n := corner (Fin.last n)

lemma compact (n : ℕ) : IsCompact (domain n) := isCompact_stdSimplex .. 

variable {k m n : ℕ}

lemma weights (t : Point n) : ∑ i, t.val i = 1 := t.property.2
lemma positive (t : Point n) (i : Fin (n+1)) : 0 ≤ t.val i := t.property.1 i

section Mix
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear in the ambient barycentric coordinates. -/
def mix (v : Fin (n+1) → E) : Param n →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj (R:=ℝ) i).smulRight (v i)

lemma mix_apply (v : Fin (n+1) → E) (t : Param n) :
    mix v t = ∑ i, t i • v i := by
  rw [mix,sum_apply]
  rfl

lemma mix_corner (v : Fin (n+1) → E) (i : Fin (n+1)) :
    mix v (corner i).val = v i := by
  rw [mix_apply]
  simp [Pi.single_apply,ite_smul]

lemma mix_const (x : E) (t : Point n) : mix (fun _ => x) t.val = x := by
  rw [mix_apply,← Finset.sum_smul,weights,one_smul]

lemma mix_sub (v w : Fin (n+1) → E) (t : Param n) :
    mix (fun i => v i - w i) t = mix v t - mix w t := by
  simp only [mix_apply,smul_sub,Finset.sum_sub_distrib]

end Mix

def interpolate (v : Fin (n+1) → Point m) := mix (fun i => (v i).val)

lemma interpolate_apply (v : Fin (n+1) → Point m) (t : Param n) (j : Fin (m+1)) :
    interpolate v t j = ∑ i, t i * (v i).val j := by
  rw [interpolate,mix_apply,Finset.sum_apply]
  rfl

lemma interpolate_mem (v : Fin (n+1) → Point m) :
    MapsTo (interpolate v) (domain n) (domain m) := by
  intro t ht
  constructor
  · intro j
    rw [interpolate_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ht.1 i) (positive (v i) j)
  · simp_rw [interpolate_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,weights,mul_one]
    exact ht.2

def bary (v : Fin (n+1) → Point m) (t : Point n) : Point m :=
  ⟨interpolate v t.val,interpolate_mem v t.property⟩

lemma bary_at (v : Fin (n+1) → Point m) (t : Point n) (j : Fin (m+1)) :
    (bary v t).val j = ∑ i, t.val i * (v i).val j := interpolate_apply v _ _

@[simp] lemma bary_corner (v : Fin (n+1) → Point m) (i : Fin (n+1)) :
    bary v (corner i) = v i :=
  Subtype.ext (mix_corner (fun i => (v i).val) i)

@[simp] lemma bary_identity (t : Point n) : bary corner t = t := by
  apply Subtype.ext
  funext j
  rw [bary_at]
  simp [Pi.single_apply]

lemma mix_bary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin (n+1) → Point m) (w : Fin (m+1) → E) (t : Point n) :
    mix w (bary v t).val = mix (fun i => mix w (v i).val) t.val := by
  change mix w (mix (fun i => (v i).val) t.val) = _
  rw [mix_apply (fun i => (v i).val),map_sum]
  simp_rw [map_smul]
  exact (mix_apply _ _).symm

lemma bary_comp (v : Fin (n+1) → Point m) (w : Fin (k+1) → Point n) (t : Point k) :
    bary v (bary w t) = bary (fun i => bary v (w i)) t :=
  Subtype.ext (mix_bary w (fun i => (v i).val) t)

def facePoints (i : Fin (n+2)) : Fin (n+1) → Point (n+1) :=
  fun j => corner (i.succAbove j)

def midpoint (x y : Point n) : Point n :=
  ⟨(1/2:ℝ) • x.val + (1/2:ℝ) • y.val,
    (convex_stdSimplex ℝ (Fin (n+1))) x.property y.property
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)⟩

lemma midpoint_apply (x y : Point n) (i : Fin (n+1)) :
    (midpoint x y).val i = 1/2 * x.val i + 1/2 * y.val i := rfl

@[simp] lemma bary_midpoint (v : Fin (n+1) → Point m) (x y : Point n) :
    bary v (midpoint x y) = midpoint (bary v x) (bary v y) := by
  apply Subtype.ext
  change interpolate v ((1/2:ℝ) • x.val + (1/2:ℝ) • y.val) =
    (1/2:ℝ) • interpolate v x.val + (1/2:ℝ) • interpolate v y.val
  rw [map_add,map_smul,map_smul]

end FiniteOrderTools.AffinePlot
