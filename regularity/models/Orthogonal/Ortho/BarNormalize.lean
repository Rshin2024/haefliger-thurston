import Ortho.BarStep

/-!
# Normalizing rows in order produces an orthonormalizing factor

Each correction leaves the preceding rows normalized. The construction
works also for the empty basis in dimension zero.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoReduction.Form
open scoped Topology unitInterval RealInnerProductSpace
variable {n : ℕ} {X : Type} [TopologicalSpace X] (b : Form n) (i : Fin n)

def Fixed (i : Fin n) : Prop := ∀ x, b.row (axis i) x = ⟪axis i,x⟫

lemma step_axis : (b.step i 1).val (axis i) = b.length i • axis i := by
  rw [step_val,raw_axis]
  simp

lemma inv_step_axis : ((b.step i 1)⁻¹).val (axis i) = (b.length i)⁻¹ • axis i := by
  apply (ContinuousLinearEquiv.ofUnit (b.step i 1)).injective
  change (b.step i 1).val _ = (b.step i 1).val _
  rw [cancel_inv,map_smul,step_axis,smul_smul,inv_mul_cancel₀ (b.length_pos i).ne',one_smul]

lemma fixed_new : (b.change (b.step i 1)).Fixed i := by
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, (b.step i 1).val y = x := ⟨_,cancel_inv _ _⟩
  rw [change_apply,inv_cancel,inv_step_axis,b.symm,map_smul,smul_eq_mul,b.symm y,
    step_val,raw_apply,inner_add_right,real_inner_smul_right,inner_axis,ite_eq_left rfl]
  simp

lemma fixed_old {j : Fin n} (hj : j ≠ i) (h : b.Fixed j) :
    (b.change (b.step i 1)).Fixed j := by
  have e : (b.step i 1).val (axis j) = axis j := by
    rw [step_val,raw_apply,b.symm,h]
    simp [inner_axis,hj,hj.symm]
  have he : ((b.step i 1)⁻¹).val (axis j) = axis j :=
    (congrArg ((b.step i 1)⁻¹).val e.symm).trans (inv_cancel _ _)
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, (b.step i 1).val y = x := ⟨_,cancel_inv _ _⟩
  rw [change_apply,he,inv_cancel,h,step_val,raw_apply,inner_add_right,real_inner_smul_right]
  simp [inner_axis,hj]

lemma eq_standard (h : ∀ j, b.Fixed j) : b = standard n := by
  apply ext
  intro x y
  have e (j : Fin n) : b.row x (axis j) = (standard n).row x (axis j) := by
    rw [b.symm,h j,real_inner_comm]
    rfl
  let u := EuclideanSpace.basisFun (Fin n) ℝ
  have hu (j : Fin n) : b.row x (u j) = (standard n).row x (u j) := e j
  rw [← u.sum_repr y,map_sum,map_sum]
  simp only [map_smul,hu]

/-- Use the completed previous change of coordinates to compute the
next factor, then deform all the factors simultaneously. -/
def partialFactor : ℕ → I → G n
  | 0, _ => 1
  | p+1, s => if h : p < n then
      (b.change (partialFactor p 1)).step ⟨p,h⟩ s * partialFactor p s
    else 1

lemma partial_succ {p : ℕ} (hp : p < n) (s : I) :
    b.partialFactor (p+1) s =
      (b.change (b.partialFactor p 1)).step ⟨p,hp⟩ s * b.partialFactor p s := by
  rw [partialFactor,dite_eq_left hp]

lemma partial_fixed (p : ℕ) (hp : p ≤ n) :
    ∀ i : Fin n, i.val < p → (b.change (b.partialFactor p 1)).Fixed i := by
  induction p with
  | zero => exact fun i hi => (Nat.not_lt_zero i.val hi).elim
  | succ p ih =>
    intro j hj
    rw [partial_succ _ hp,change_mul]
    by_cases e : j = ⟨p,hp⟩
    · subst j
      exact fixed_new _ _
    have hne : j.val ≠ p := fun q => e (Fin.ext q)
    exact fixed_old _ _ e (ih (by omega) j (by omega))

lemma partial_zero (p : ℕ) : b.partialFactor p 0 = 1 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [partialFactor]
    split
    · rw [step_zero,one_mul,ih]
    rfl

lemma standard_partial (p : ℕ) (s : I) : (standard n).partialFactor p s = 1 := by
  induction p generalizing s with
  | zero => rfl
  | succ p ih =>
    rw [partialFactor]
    split
    · rw [ih,change_one,step_standard,one_mul,ih]
    rfl

lemma Varies.partial {b : X → Form n} (h : Varies b)
    {t : X → I} (ht : Continuous t) (p : ℕ) :
    Continuous (fun x => (b x).partialFactor p (t x)) := by
  induction p generalizing t with
  | zero => exact continuous_const
  | succ p ih =>
    by_cases hp : p < n
    · simp only [partial_succ _ hp]
      exact ((h.change (ih (t:=fun _ => 1) continuous_const)).step ht _).mul (ih ht)
    simp only [partialFactor,dite_eq_right hp]
    exact continuous_const

def factor (s : I) : G n := b.partialFactor n s

lemma factor_zero : b.factor 0 = 1 := b.partial_zero _

lemma factor_standard (s : I) : (standard n).factor s = 1 := standard_partial _ _

lemma normalized : b.change (b.factor 1) = standard n :=
  eq_standard _ (fun j => b.partial_fixed n le_rfl j j.isLt)

lemma isometry (x y : Model n) :
    ⟪(b.factor 1).val x,(b.factor 1).val y⟫ = b.row x y := by
  change (standard n).row ((b.factor 1).val x) ((b.factor 1).val y) = _
  rw [← b.normalized,change_apply,inv_cancel,inv_cancel]

lemma Varies.factor {b : X → Form n} (h : Varies b)
    {t : X → I} (ht : Continuous t) :
    Continuous (fun x => (b x).factor (t x)) := h.partial ht _

end HaefligerThurston.Geometric.OrthoReduction.Form
