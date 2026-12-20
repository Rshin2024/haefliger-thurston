import Uniform.Question

/-! The all-pairs endomorphism model of the linear nerve is homeomorphic
in each degree to the ordinary product of consecutive invertible edges. -/
noncomputable section
namespace RegularityProfile.Audit

variable {n k : ℕ}

/-- The reverse coordinate supplies the inverse, including at repeated indices. -/
def linearEdge (A : LinearNerve n k) (i j : V k) : (Matrix n)ˣ :=
  ⟨A.val i j, A.val j i, (A.property.2 j i j).symm.trans (A.property.1 j),
    (A.property.2 i j i).symm.trans (A.property.1 i)⟩

theorem linearEdge_mul (A : LinearNerve n k) (i j l : V k) :
    linearEdge A i l = linearEdge A j l * linearEdge A i j :=
  Units.ext (A.property.2 i j l)

def linearEdges (A : LinearNerve n k) (i : Fin k) : (Matrix n)ˣ :=
  linearEdge A i.castSucc i.succ

private def linearPrefix (a : Fin k → (Matrix n)ˣ) : V k → (Matrix n)ˣ :=
  Fin.induction (motive := fun _ => (Matrix n)ˣ) 1 (fun i u => a i * u)

private lemma prefix_zero (a : Fin k → (Matrix n)ˣ) : linearPrefix a 0 = 1 :=
  Fin.induction_zero ..

private lemma prefix_succ (a : Fin k → (Matrix n)ˣ) (i : Fin k) :
    linearPrefix a i.succ = a i * linearPrefix a i.castSucc :=
  Fin.induction_succ ..

private lemma prefix_edges (A : LinearNerve n k) (i : V k) :
    linearPrefix (linearEdges A) i = linearEdge A 0 i := by
  induction i using Fin.induction with
  | zero => exact (prefix_zero _).trans (Units.ext (A.property.1 0).symm)
  | succ i ih =>
    rw [prefix_succ, ih]
    exact (linearEdge_mul A 0 i.castSucc i.succ).symm

/-- Write the arrow from i to j as the prefix at j times the inverse prefix at i. -/
def expandLinear (a : Fin k → (Matrix n)ˣ) : LinearNerve n k where
  val i j := (linearPrefix a j * (linearPrefix a i)⁻¹).val
  property := by
    dsimp only
    constructor
    · intro i
      simp only [mul_inv_cancel, Units.val_one]
    · intro i j l
      rw [← Units.val_mul, ← mul_assoc, inv_mul_cancel_right]

theorem expandLinear_edges (A : LinearNerve n k) : expandLinear (linearEdges A) = A := by
  apply Subtype.ext
  funext i j
  change (linearPrefix (linearEdges A) j * (linearPrefix (linearEdges A) i)⁻¹).val = _
  rw [prefix_edges, prefix_edges, linearEdge_mul A 0 i j, mul_inv_cancel_right]
  rfl

theorem linearEdges_expand (a : Fin k → (Matrix n)ˣ) : linearEdges (expandLinear a) = a := by
  funext i
  apply Units.ext
  change (linearPrefix a i.succ * (linearPrefix a i.castSucc)⁻¹).val = _
  rw [prefix_succ, mul_inv_cancel_right]

theorem linearEdge_continuous (n : ℕ) (i j : V k) :
    Continuous (fun A : LinearNerve n k => linearEdge A i j) := by
  apply Units.continuous_iff.mpr
  exact ⟨(continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val),
    (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)⟩

private lemma prefix_continuous (n : ℕ) (i : V k) :
    Continuous (fun a : Fin k → (Matrix n)ˣ => linearPrefix a i) := by
  induction i using Fin.induction with
  | zero =>
    simp only [prefix_zero]
    exact continuous_const
  | succ i ih =>
    simp only [prefix_succ]
    exact (continuous_apply i).mul ih

def linearHomeo (n k : ℕ) : LinearNerve n k ≃ₜ (Fin k → (Matrix n)ˣ) where
  toFun := linearEdges
  invFun := expandLinear
  left_inv := expandLinear_edges
  right_inv := linearEdges_expand
  continuous_toFun := continuous_pi fun i => linearEdge_continuous n i.castSucc i.succ
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_pi fun j =>
      Units.continuous_val.comp ((prefix_continuous n j).mul (prefix_continuous n i).inv)

theorem linearHomeo_apply (A : LinearNerve n k) (i : Fin k) :
    (linearHomeo n k A i).val = A.val i.castSucc i.succ := rfl

theorem linearHomeo_inv_apply (A : LinearNerve n k) (i : Fin k) :
    ((linearHomeo n k A i)⁻¹).val = A.val i.succ i.castSucc := rfl

end RegularityProfile.Audit
