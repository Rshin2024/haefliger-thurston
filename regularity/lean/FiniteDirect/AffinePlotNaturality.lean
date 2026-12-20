import FiniteDirect.AffinePlotBlend

/-!
# Face compatibility of the straightening prism

Deleting a prism vertex restricts its parametrization. Restricting the
original plot to a face changes the interpolant by one constant right
translation. This is exactly the quotient used by the chain model.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot
open Rapid Set Filter Topology Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}

lemma Plot.normalize_pull {f : Point n → Diff E} (h : Admits f) (v : Fin (m+1) → Point n) :
    (Plot.normalize f h).pull v = Plot.normalize _ (h.pull v) := by
  apply Plot.ext
  intro t
  rw [Plot.pull_apply]
  change (f (bary v t) * (f (last n))⁻¹) * (f (v (Fin.last m)) * (f (last n))⁻¹)⁻¹ =
    f (bary v t) * (f (bary v (corner (Fin.last m))))⁻¹
  rw [bary_corner,mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right]

namespace Prism

lemma point_face (v : Fin (m+2) → Mark n) (i : Fin (m+2)) (t : Point m) :
    point v (bary (facePoints i) t) = point (fun j => v (i.succAbove j)) t := by
  rw [point,bary_comp]
  simp only [facePoints,bary_corner]
  rfl

lemma time_face (v : Fin (m+2) → Mark n) (i : Fin (m+2)) (t : Point m) :
    time v (bary (facePoints i) t) = time (fun j => v (i.succAbove j)) t := by
  rw [time,stamp,mix_bary]
  have e (j : Fin (m+1)) : mix (fun k => (v k).2.val) (facePoints i j).val =
      (v (i.succAbove j)).2.val := mix_corner (fun k => (v k).2.val) (i.succAbove j)
  simp_rw [e]
  rfl

def liftFace (i : Fin (n+2)) (a : Mark n) : Mark (n+1) :=
  (bary (facePoints i) a.1,a.2)

lemma value_face (σ : Plot E (n+1)) (i : Fin (n+2)) (p : Point n) (r : ℝ) (x : E) :
    value (σ.face i) p r x =
      value σ (bary (facePoints i) p) r ((σ.val (facePoints i (Fin.last n)))⁻¹ • x) := by
  rw [value,value,Plot.face,Plot.pull_apply,mul_smul,mix_bary]
  congr 2
  apply congrArg (fun w : Fin (n+1) → E => mix w p.val)
  funext j
  rw [Plot.pull_apply,bary_corner,mul_smul]
  rw [facePoints,mix_corner]

lemma lifted_point (v : Fin (m+1) → Mark n) (i : Fin (n+2)) (t : Point m) :
    point (liftFace i ∘ v) t = bary (facePoints i) (point v t) := by
  rw [point,point,bary_comp]
  rfl

lemma lifted_time (v : Fin (m+1) → Mark n) (i : Fin (n+2)) (t : Point m) :
    time (liftFace i ∘ v) t = time v t := rfl

lemma point_low (t : Point n) : point low t = t := bary_identity t
lemma point_high (t : Point n) : point high t = t := bary_identity t
lemma time_low (t : Point n) : time low t = 0 := mix_const (0:ℝ) t
lemma time_high (t : Point n) : time high t = 1 := mix_const (1:ℝ) t

variable [FiniteDimensional ℝ E]

lemma sweep_face {σ : Plot E n} (h : Thin σ) (v : Fin (m+2) → Mark n) (i : Fin (m+2)) :
    (sweep σ v).face i = sweep σ (fun j => v (i.succAbove j)) := by
  rw [Plot.face,sweep,sweep,Plot.normalize_pull]
  apply (Plot.normalize_eq _ _).mpr
  refine ⟨1,?_⟩
  intro t
  rw [mul_one]
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
  intro x
  change raw σ v (bary (facePoints i) t) • x = _
  rw [raw_apply h,raw_apply h,point_face,time_face]

lemma sweep_side {σ : Plot E (n+1)} (h : Thin σ) (i : Fin (n+2))
    (v : Fin (m+1) → Mark n) :
    sweep (σ.face i) v = sweep σ (liftFace i ∘ v) := by
  rw [sweep,sweep]
  apply (Plot.normalize_eq _ _).mpr
  refine ⟨(σ.val (facePoints i (Fin.last n)))⁻¹,?_⟩
  intro t
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
  intro x
  rw [mul_smul,raw_apply (h.face i),raw_apply h,lifted_time,lifted_point,value_face]

lemma sweep_low {σ : Plot E n} (h : Thin σ) : sweep σ low = σ := by
  apply Eq.trans _ σ.normalized
  rw [sweep,Plot.normalize_eq]
  refine ⟨1,?_⟩
  intro t
  rw [mul_one]
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
  intro x
  rw [raw_apply h,point_low,time_low,value,sub_zero,one_smul,zero_smul,add_zero]

lemma sweep_high {σ : Plot E n} (h : Thin σ) :
    sweep σ high = affine (fun i => σ.val (corner i)) := by
  apply Eq.trans _ (Plot.normalized _)
  rw [sweep,Plot.normalize_eq]
  refine ⟨1,?_⟩
  intro t
  rw [mul_one]
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
  intro x
  rw [raw_apply h,point_high,time_high,value,sub_self,zero_smul,zero_add,one_smul,
    affine_action h.vertices σ.based]

lemma sweep_bar {σ : Plot E 2} (h : Thin σ) :
    sweep σ high = bar₂ (pair σ).1 (pair σ).2 := by
  have e : (fun i : Fin 3 => σ.val (corner i)) = vertices₂ (pair σ).1 (pair σ).2 := by
    funext i
    fin_cases i
    · exact (inv_mul_cancel_right _ _).symm
    · rfl
    · exact σ.based
  rw [sweep_high h,e,bar₂]

end Prism
end FiniteOrderTools.AffinePlot
