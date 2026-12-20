import Ortho.BarNormalize

/-!
# A weighted metric on each vertex of a linear string

All metrics come from the same convex combination, expressed in
different coordinates. Zero-weight entries do not affect it.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoReduction
open scoped Topology unitInterval RealInnerProductSpace
open Hur (S insert insert_zero insert_other)
variable {n k : ℕ} {X : Type} [TopologicalSpace X]

abbrev Matrices (n k : ℕ) := Lists (G n) k
abbrev Orthogonals (n k : ℕ) := Lists (orthogonal n) k

def metricRow (t : S k) (A : Matrices n k) (i : IX k) (x : Model n) : Model n →L[ℝ] ℝ :=
  ∑ j, t.val j • ((innerSL ℝ ((A.val i j).val x)).comp (A.val i j).val)

lemma row_apply (t : S k) (A : Matrices n k) (i : IX k) (x y : Model n) :
    metricRow t A i x y = ∑ j, t.val j * ⟪(A.val i j).val x,(A.val i j).val y⟫ := by
  simp only [metricRow,sum_apply,smul_apply,
    ContinuousLinearMap.comp_apply,innerSL_apply_apply,smul_eq_mul]

def metric (t : S k) (A : Matrices n k) (i : IX k) : Form n where
  row := metricRow t A i
  symm x y := by
    rw [row_apply,row_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (t.val j * ·) (real_inner_comm _ _)
  positive x hx := by
    rw [row_apply]
    have nz : ∃ j, t.val j ≠ 0 := by
      by_contra! h
      exact zero_ne_one ((Finset.sum_eq_zero (s:=Finset.univ) (fun j _ => h j)).symm.trans
        t.property.2)
    obtain ⟨j,hj⟩ := nz
    exact Finset.sum_pos' (fun a _ => mul_nonneg (t.property.1 a) real_inner_self_nonneg)
      ⟨j,Finset.mem_univ j,mul_pos (lt_of_le_of_ne (t.property.1 j) hj.symm)
        (real_inner_self_pos.mpr (nonsingular _ hx))⟩

lemma metric_apply (t : S k) (A : Matrices n k) (i : IX k) (x y : Model n) :
    (metric t A i).row x y = ∑ j, t.val j * ⟪(A.val i j).val x,(A.val i j).val y⟫ :=
  row_apply t A i x y

lemma metric_varies {t : X → S k} {A : X → Matrices n k}
    (ht : Continuous t) (ha : Continuous A) (i : IX k) :
    Form.Varies (fun x => metric (t x) (A x) i) := by
  intro u v hu hv
  simp only [metric_apply]
  apply continuous_finsetSum
  intro j _
  have c : Continuous (fun x => ((A x).val i j).val) :=
    Units.continuous_val.comp
      ((continuous_apply j).comp ((continuous_apply i).comp ha.subtype_val))
  exact ((continuous_apply j).comp ht.subtype_val).mul
    ((c.clm_apply hu).inner (c.clm_apply hv))

lemma metric_transport (t : S k) (A : Matrices n k) (i j : IX k) (x y : Model n) :
    (metric t A j).row ((A.val i j).val x) ((A.val i j).val y) =
      (metric t A i).row x y := by
  rw [metric_apply,metric_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [A.property.product i j l]
  rfl

lemma metric_face (t : S k) (A : Matrices n (k+1)) (p : IX (k+1)) (i : IX k) :
    metric (insert p t) A (p.succAbove i) =
      metric t (restrictG _ p.succAbove A) i := by
  apply Form.ext
  intro x y
  rw [metric_apply,metric_apply,Fin.sum_univ_succAbove _ p,insert_zero,zero_mul,zero_add]
  exact Finset.sum_congr rfl fun j _ => by rw [insert_other]; rfl

def forget (U : Orthogonals n k) : Matrices n k :=
  ⟨fun i j => (U.val i j).val,
    fun i => congrArg Subtype.val (U.property.identity i),
    fun i j l => congrArg Subtype.val (U.property.product i j l)⟩

lemma forget_injective : Function.Injective (forget (n:=n) (k:=k)) := by
  intro U V h
  exact Subtype.ext (funext fun i => funext fun j => Subtype.ext
    (congrArg (fun p : Matrices n k => p.val i j) h))

lemma forget_cont (n k : ℕ) : Continuous (forget (n:=n) (k:=k)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => continuous_pi fun j => continuous_subtype_val.comp
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

lemma metric_standard (t : S k) (U : Orthogonals n k) (i : IX k) :
    metric t (forget U) i = Form.standard n := by
  apply Form.ext
  intro x y
  rw [metric_apply]
  have e (j : IX k) :
      ⟪((forget U).val i j).val x,((forget U).val i j).val y⟫ = ⟪x,y⟫ :=
    (U.val i j).property x y
  simp only [e,← Finset.sum_mul,t.property.2,one_mul]
  rfl

end HaefligerThurston.Geometric.OrthoReduction
