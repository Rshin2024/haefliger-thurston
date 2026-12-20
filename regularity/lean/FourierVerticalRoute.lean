import FourierVerticalPrepare
/-!
# Short radial paths and their elementary metric estimates
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

abbrev Tick := Set.Icc (0:ℝ) 1

def route (s : Tick) (t : Point n) : Point n :=
  ⟨(1-s.val) • (AffinePlot.last n).val+s.val • t.val,
    convex_stdSimplex ℝ (Fin (n+1)) (AffinePlot.last n).property t.property
      (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel _ _)⟩

lemma route_at (s : Tick) : route s (AffinePlot.last n)=AffinePlot.last n := by
  apply Subtype.ext
  dsimp only [route]
  rw [←add_smul,sub_add_cancel,one_smul]

lemma route_start (t : Point n) : route 0 t=AffinePlot.last n := by
  apply Subtype.ext
  change (1-(0:ℝ)) • _+(0:ℝ) • t.val=_
  rw [sub_zero,one_smul,zero_smul,add_zero]

lemma route_end (t : Point n) : route 1 t=t := by
  apply Subtype.ext
  change (1-(1:ℝ)) • _+(1:ℝ) • t.val=_
  rw [sub_self,zero_smul,one_smul,zero_add]

lemma route_distance (s : Tick) (t u : Point n) : dist (route s t) (route s u) ≤ dist t u := by
  rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
  dsimp only [route]
  rw [
    add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) s.property.2

lemma point_bound (t : Point n) : ‖t.val‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (AffinePlot.positive t i)]
  exact (mem_Icc_of_mem_stdSimplex t.property i).2

lemma route_short (s t : Tick) (p : Point n) : dist (route s p) (route t p) ≤ 2*|s.val-t.val| := by
  rw [Subtype.dist_eq,dist_eq_norm]
  dsimp only [route]
  rw [add_sub_add_comm,←sub_smul,←sub_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,show (1-s.val)-(1-t.val)=-(s.val-t.val) by ring,norm_neg,
    Real.norm_eq_abs,two_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (point_bound (AffinePlot.last n)))
    (mul_le_of_le_one_right (abs_nonneg _) (point_bound p))


end HaefligerThurston.Fourier.Vertical
