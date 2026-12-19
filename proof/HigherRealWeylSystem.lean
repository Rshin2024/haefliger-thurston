import HigherRealCoordinates

/-! Evaluation of the coefficient ring in any system of commuting
coordinate operators with invertible Laurent shifts. -/

noncomputable section
namespace HaefligerThurston.Pinned.Universal
open Module MvPolynomial
open scoped IsMulCommutative

variable {R J Y : Type} [DecidableEq R] [DecidableEq J]
    [AddCommGroup Y] [Module ℚ Y]

structure System (R J Y : Type) [DecidableEq R] [DecidableEq J]
    [AddCommGroup Y] [Module ℚ Y] where
  X : Coord R J → End ℚ Y
  D : Coord R J → End ℚ Y
  T : Option J → (End ℚ Y)ˣ
  XX : ∀ i j, Commute (X i) (X j)
  DD : ∀ i j, Commute (D i) (D j)
  TT : ∀ c d, Commute (T c : End ℚ Y) (T d)
  XT : ∀ i c, Commute (X i) (T c)
  DT : ∀ i c, Commute (D i) (T c)
  DX : ∀ i j, D i * X j - X j * D i = if i=j then 1 else 0

namespace System
variable (W : System R J Y)

def generating : Set (End ℚ Y) :=
  Set.range W.X ∪ Set.range (fun c => (W.T c : End ℚ Y)) ∪
    Set.range (fun c => (↑(W.T c)⁻¹ : End ℚ Y))

def scalarRing : Subalgebra ℚ (End ℚ Y) := Algebra.adjoin ℚ W.generating

instance : IsMulCommutative W.scalarRing := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ((⟨a,rfl⟩|⟨a,rfl⟩)|⟨a,rfl⟩) _ ((⟨b,rfl⟩|⟨b,rfl⟩)|⟨b,rfl⟩)
  · exact (W.XX a b).eq
  · exact (W.XT a b).eq
  · exact (W.XT a b).units_inv_right.eq
  · exact (W.XT b a).symm.eq
  · exact (W.TT a b).eq
  · exact (W.TT a b).units_inv_right.eq
  · exact (W.XT b a).symm.units_inv_left.eq
  · exact (W.TT a b).units_inv_left.eq
  · exact (W.TT a b).units_inv_left.units_inv_right.eq

def coords (i : Coord R J) : W.scalarRing :=
  ⟨W.X i, Algebra.subset_adjoin (s:=W.generating) (.inl (.inl ⟨i,rfl⟩))⟩

def shifts (c : Option J) : W.scalarRingˣ where
  val := ⟨W.T c,Algebra.subset_adjoin (s:=W.generating) (.inl (.inr ⟨c,rfl⟩))⟩
  inv := ⟨↑(W.T c)⁻¹,Algebra.subset_adjoin (s:=W.generating) (.inr ⟨c,rfl⟩)⟩
  val_inv := Subtype.ext (W.T c).val_inv
  inv_val := Subtype.ext (W.T c).inv_val

variable [Fintype J]

def coeff : Base R J →ₐ[ℚ] End ℚ Y :=
  W.scalarRing.val.comp (evaluateBase W.coords W.shifts)

lemma coeff_position (i : Coord R J) : W.coeff (position i) = W.X i := by
  rw [coeff,AlgHom.comp_apply,evaluateBase_position];rfl

lemma coeff_time (c : Option J) : W.coeff (time R c) = W.T c := by
  rw [coeff,AlgHom.comp_apply,evaluateBase_time];rfl

lemma coeff_inverse (c : Option J) : W.coeff (↑(time R c)⁻¹) = ↑(W.T c)⁻¹ := by
  have h : Units.map W.coeff.toMonoidHom (time R c) = W.T c :=
    Units.ext (W.coeff_time c)
  exact congrArg Units.val ((map_inv (Units.map W.coeff.toMonoidHom) (time R c)).trans
    (congrArg Inv.inv h))

def cell : Ordered.Cell (Base R J) (Coord R J) Y := ⟨W.coeff,W.D,W.DD⟩

def eval : Y →ₗ[ℚ] Symbol R J →ₗ[ℚ] Y := Ordered.evaluateAt W.cell

lemma eval_C (v : Y) (b : Base R J) : W.eval v (C b) = W.coeff b v := by
  rw [eval,Ordered.evaluateAt_apply,Ordered.act_C];rfl

lemma eval_one (v : Y) : W.eval v 1 = v := by
  rw [eval,Ordered.evaluateAt_apply,Ordered.act_one,End.one_apply]

lemma eval_D (v : Y) (p : Symbol R J) (j : Coord R J) :
    W.eval v (MvPolynomial.X j * p) = W.D j (W.eval v p) := by
  rw [eval,Ordered.evaluateAt_apply,Ordered.act_X,End.mul_apply];rfl

lemma eval_X (v : Y) (p : Symbol R J) (j : Coord R J) :
    W.eval v (Ordered.mulX (position j) j p) = W.X j (W.eval v p) := by
  have he (i : Coord R J) :
      W.cell.D i * W.cell.coeff (position j) - W.cell.coeff (position j) * W.cell.D i =
        if i=j then 1 else 0 := by
    rw [show W.cell.coeff = W.coeff from rfl,W.coeff_position]
    exact W.DX i j
  rw [eval,Ordered.evaluateAt_apply,Ordered.act_coordinate W.cell _ _ he,End.mul_apply,
    show W.cell.coeff = W.coeff from rfl,W.coeff_position]
  rfl

lemma eval_T (v : Y) (p : Symbol R J) (c : Option J) :
    W.eval v (C (time R c : Base R J) * p) = (W.T c : End ℚ Y) (W.eval v p) := by
  have he : W.cell.coeff (time R c) = W.T c := W.coeff_time c
  rw [eval,Ordered.evaluateAt_apply,Ordered.act_constant _ _ (fun j => by
    rw [he];exact W.DT j c),End.mul_apply,he]
  rfl

lemma eval_inv (v : Y) (p : Symbol R J) (c : Option J) :
    W.eval v (C (↑(time R c)⁻¹ : Base R J) * p) = (↑(W.T c)⁻¹ : End ℚ Y) (W.eval v p) := by
  have he : W.cell.coeff (↑(time R c)⁻¹) = ↑(W.T c)⁻¹ := W.coeff_inverse c
  rw [eval,Ordered.evaluateAt_apply,Ordered.act_constant _ _ (fun j => by
    rw [he];exact (W.DT j c).units_inv_right),End.mul_apply,he]
  rfl

end System
end HaefligerThurston.Pinned.Universal
