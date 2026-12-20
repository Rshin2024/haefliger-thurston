import Ortho.Reduction

/-!
# The target is the fat bar on the usual products of orthogonal matrices

A simplex can be presented by just its consecutive arrows. At a middle
face the later matrix in the string multiplies the earlier one on the left.
-/

noncomputable section
namespace RegularityProfile.Ortho
open HaefligerThurston.Geometric (bar Lists restrictG)
open HaefligerThurston.Geometric.OrthoReduction (OMatrix)

variable {n k : ℕ}

abbrev OString (n k : ℕ) := Fin k → ↥(_root_.Matrix.orthogonalGroup (Fin n) ℝ)

private def leg (a : OString n k) : V k → OMatrix n :=
  Fin.induction (motive := fun _ => OMatrix n) 1 (fun i u => a i * u)

private lemma leg_zero (a : OString n k) : leg a 0 = 1 := Fin.induction_zero ..

private lemma leg_succ (a : OString n k) (i : Fin k) :
    leg a i.succ = a i * leg a i.castSucc := Fin.induction_succ ..

private def cut (p : Lists (OMatrix n) k) : OString n k :=
  fun i => p.val i.castSucc i.succ

private lemma leg_cut (p : Lists (OMatrix n) k) (i : V k) : leg (cut p) i = p.val 0 i := by
  induction i using Fin.induction with
  | zero => exact (leg_zero _).trans (p.property.identity 0).symm
  | succ i ih =>
    rw [leg_succ, ih]
    exact (p.property.product 0 i.castSucc i.succ).symm

def complete (a : OString n k) : Lists (OMatrix n) k where
  val i j := leg a j * (leg a i)⁻¹
  property := by
    constructor
    · exact fun i => mul_inv_cancel _
    · intro i j l
      rw [← mul_assoc, inv_mul_cancel_right]

private lemma leg_continuous (i : V k) : Continuous (fun a : OString n k => leg a i) := by
  let : IsTopologicalGroup (OMatrix n) := matrix_topology n
  induction i using Fin.induction with
  | zero =>
    simp only [leg_zero]
    exact continuous_const
  | succ i ih =>
    simp only [leg_succ]
    exact (continuous_apply i).mul ih

def edgeHomeo (n k : ℕ) : Lists (OMatrix n) k ≃ₜ OString n k where
  toFun := cut
  invFun := complete
  left_inv p := by
    apply Subtype.ext
    funext i j
    change leg (cut p) j * (leg (cut p) i)⁻¹ = p.val i j
    rw [leg_cut,leg_cut,p.property.product 0 i j,mul_inv_cancel_right]
  right_inv a := by
    funext i
    change leg a i.succ * (leg a i.castSucc)⁻¹ = _
    rw [leg_succ,mul_inv_cancel_right]
  continuous_toFun := continuous_pi fun i =>
    (continuous_apply i.succ).comp ((continuous_apply i.castSucc).comp continuous_subtype_val)
  continuous_invFun := by
    let : IsTopologicalGroup (OMatrix n) := matrix_topology n
    exact (continuous_pi fun i => continuous_pi fun j =>
      (leg_continuous j).mul (leg_continuous i).inv).subtype_mk _

def edgeFace (n k : ℕ) (p : V (k+1)) (a : OString n (k+1)) : OString n k :=
  edgeHomeo n k (restrictG (OMatrix n) p.succAbove ((edgeHomeo n (k+1)).symm a))

theorem edgeFace_formula (a : OString n (k+1)) (p : V (k+1)) (i : Fin k) :
    edgeFace n k p a i =
      if i.val+1 < p.val then a i.castSucc
      else if p.val ≤ i.val then a i.succ
      else a i.succ * a i.castSucc := by
  obtain ⟨x,rfl⟩ := (edgeHomeo n (k+1)).surjective a
  rw [edgeFace,Homeomorph.symm_apply_apply]
  change x.val (p.succAbove i.castSucc) (p.succAbove i.succ) = _
  split
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val < p.val; omega),
        Fin.succAbove_of_castSucc_lt _ _ (by change i.val+1 < p.val; omega)]
    rfl
  split
  · rw [Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ i.val; omega),
        Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ i.val+1; omega)]
    rfl
  rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val < p.val; omega),
      Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ i.val+1; omega)]
  exact x.property.product i.castSucc.castSucc i.castSucc.succ i.succ.succ

abbrev StringBO (n : ℕ) := Quot (Face (edgeFace n))

def stringsHomeo (n : ℕ) : StringBO n ≃ₜ BO n :=
  (Compare.infinity (edgeFace n)).trans
    (PlainHaefliger.Realization.homeo (N:=OString n) (d:=edgeFace n)
      (D:=bar (OMatrix n)) (fun k => (edgeHomeo n k).symm)
      (fun _ _ _ => (edgeHomeo n _).symm_apply_apply _))

theorem stringsHomeo_cell (t : Δ k) (a : OString n k) :
    stringsHomeo n (Quot.mk (Face (edgeFace n)) ⟨k,t,a⟩) =
      (bar (OMatrix n)).cell t (complete a) := rfl

end RegularityProfile.Ortho
