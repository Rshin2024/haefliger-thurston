import Ortho.BarBase
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Instances.Matrix

/-!
# Comparison to mathlib's real orthogonal matrices

The map is the ordinary matrix of the operator in the standard basis.
The matrix topology is the subspace topology on the entries.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoReduction
open scoped Topology RealInnerProductSpace
variable {n : ℕ}

abbrev OMatrix (n : ℕ) := ↥(Matrix.orthogonalGroup (Fin n) ℝ)

def coordinates (n : ℕ) : End n ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  (LinearMap.toContinuousLinearMap.symm.trans (LinearMap.toMatrix b b)).toContinuousLinearEquiv

lemma coordinates_apply (f : End n) :
    coordinates n f =
      LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℝ) f.toLinearMap := rfl

lemma coordinates_mul (f g : End n) :
    coordinates n (f * g) = coordinates n f * coordinates n g :=
  map_mul (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℝ))
    f.toLinearMap g.toLinearMap

lemma orthogonal_criterion (f : End n) :
    coordinates n f ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔
      ∀ x y, ⟪f x,f y⟫ = ⟪x,y⟫ := by
  let e := LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℝ)
  let L := f.toLinearMap
  change e L ∈ Matrix.unitaryGroup (Fin n) ℝ ↔ _
  rw [Matrix.mem_unitaryGroup_iff',←map_star,←map_mul,←map_one e]
  erw [e.injective.eq_iff]
  have h (x y) : ⟪x,(star L * L) y⟫ = ⟪f x,f y⟫ := by
    rw [LinearMap.star_eq_adjoint]
    exact LinearMap.adjoint_inner_right L x (L y)
  constructor
  · intro he x y
    rw [← h,he]
    rfl
  intro he
  apply LinearMap.ext
  intro y
  exact ext_inner_left ℝ fun x => (h x y).trans (he x y)

def asMatrix (A : orthogonal n) : OMatrix n :=
  ⟨coordinates n A.val.val,(orthogonal_criterion _).mpr A.property⟩

lemma asMatrix_injective : Function.Injective (asMatrix (n:=n)) :=
  fun _ _ h => Subtype.ext (Units.ext ((coordinates n).injective (congrArg Subtype.val h)))

lemma asMatrix_surjective : Function.Surjective (asMatrix (n:=n)) := by
  intro U
  let f := (coordinates n).symm U.val
  have e : coordinates n f = U.val := (coordinates n).apply_symm_apply _
  have isom : ∀ x y, ⟪f x,f y⟫ = ⟪x,y⟫ :=
    (orthogonal_criterion f).mp (e.symm ▸ U.property)
  have inj : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    by_contra ne
    have p := real_inner_self_pos.mpr ne
    rw [← isom,map_sub,h,sub_self,inner_zero_left] at p
    exact lt_irrefl _ p
  have hb : Function.Bijective f.toLinearMap :=
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  let l := (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv
  let a : G n := (ContinuousLinearEquiv.unitsEquiv ℝ _).symm l
  exact ⟨⟨a,isom⟩,Subtype.ext e⟩

def matrixIso (n : ℕ) : orthogonal n ≃* OMatrix n where
  toEquiv := Equiv.ofBijective asMatrix ⟨asMatrix_injective,asMatrix_surjective⟩
  map_mul' a b := Subtype.ext (coordinates_mul a.val.val b.val.val)

lemma matrix_continuous (n : ℕ) : Continuous (matrixIso n) := by
  change Continuous (asMatrix (n:=n))
  apply Continuous.subtype_mk
  exact (coordinates n).continuous.comp (Units.continuous_val.comp continuous_subtype_val)

lemma matrix_symm_continuous (n : ℕ) : Continuous (matrixIso n).symm := by
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  apply (Units.isOpenEmbedding_val (R:=End n)).isEmbedding.continuous_iff.mpr
  refine ((coordinates n).symm.continuous.comp continuous_subtype_val).congr ?_
  intro a
  apply (coordinates n).injective
  exact ((coordinates n).apply_symm_apply _).trans
    (congrArg Subtype.val ((matrixIso n).apply_symm_apply a)).symm

def matrixHomeo (n : ℕ) : orthogonal n ≃ₜ OMatrix n where
  toEquiv := (matrixIso n).toEquiv
  continuous_toFun := matrix_continuous n
  continuous_invFun := matrix_symm_continuous n

end HaefligerThurston.Geometric.OrthoReduction
