import HigherRealExtract
import HigherRealNaturalLift

/-! A Weyl system yields the genuine tensor-direction coefficient
representation. Its Lie law follows from generation by evaluations
of the universal direction vectors. -/

noncomputable section
namespace HaefligerThurston.Pinned.Universal
open Module MvPolynomial Laurent Pack

variable {R J Y : Type} [Fintype J] [DecidableEq R] [DecidableEq J]
    [AddCommGroup Y] [Module ℚ Y] [Fintype R]

namespace System
variable (W : System R J Y)

def derivation (f : Positive R ℚ) : End ℚ (Directions R J Y) where
  toFun := W.lie f
  map_add' v w := by
    funext κ
    simp only [lie,inCell,Pi.add_apply,map_add,Finset.sum_add_distrib,
      add_sub_add_comm]
  map_smul' c v := by
    funext κ
    simp only [lie,inCell,Pi.smul_apply,map_smul,Finset.smul_sum,smul_sub,RingHom.id_apply]

lemma derivation_extract (f : Positive R ℚ) (v : Coefficients R J) (y : Y) :
    W.derivation f (W.extract y v) = W.extract y ⁅f,v⁆ := (W.extract_lie f v y).symm

lemma spanning (v : Directions R J Y) :
    ∑ κ, W.extract (v κ) (make κ 1) = v := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · rw [extract_make,eval_one,Pi.single_eq_same]
  · intro j _ hj;rw [extract_make,Pi.single_eq_of_ne hj.symm]
  · simp

lemma derivation_ext {U V : End ℚ (Directions R J Y)}
    (h : ∀ y v, U (W.extract y v) = V (W.extract y v)) : U=V := by
  apply LinearMap.ext
  intro v
  rw [←W.spanning v,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => h _ _

def representation : Positive R ℚ →ₗ[ℚ] End ℚ (Directions R J Y) where
  toFun := W.derivation
  map_add' f g := by
    apply W.derivation_ext
    intro y v
    rw [LinearMap.add_apply,derivation_extract,derivation_extract,derivation_extract,add_lie,map_add]
  map_smul' c f := by
    apply W.derivation_ext
    intro y v
    rw [LinearMap.smul_apply,derivation_extract,derivation_extract,smul_lie,map_smul,RingHom.id_apply]

lemma lie_law (f g : Positive R ℚ) :
    W.derivation f * W.derivation g = W.derivation ⁅f,g⁆ + W.derivation g * W.derivation f := by
  apply W.derivation_ext
  intro y v
  simp only [End.mul_apply,LinearMap.add_apply,derivation_extract]
  rw [leibniz_lie,map_add]

/-- The tag keeps the chosen Weyl representation as part of the type. -/
def Fiber (_W : System R J Y) := Directions R J Y

instance : AddCommGroup W.Fiber := inferInstanceAs (AddCommGroup (Directions R J Y))
instance : Module ℚ W.Fiber := inferInstanceAs (Module ℚ (Directions R J Y))

def unpack : W.Fiber ≃ₗ[ℚ] Directions R J Y := LinearEquiv.refl ℚ _

instance : LieRingModule (Positive R ℚ) W.Fiber where
  bracket f v := W.derivation f v
  add_lie f g v := LinearMap.congr_fun (map_add W.representation f g) (W.unpack v)
  lie_add f v w := map_add (W.derivation f) (W.unpack v) (W.unpack w)
  leibniz_lie f g v := LinearMap.congr_fun (W.lie_law f g) (W.unpack v)

instance : LieModule ℚ (Positive R ℚ) W.Fiber where
  smul_lie a f v := LinearMap.congr_fun (map_smul W.representation a f) (W.unpack v)
  lie_smul a f v := map_smul (W.derivation f) a (W.unpack v)

lemma unpack_lie (f : Positive R ℚ) (v : W.Fiber) :
    W.unpack ⁅f,v⁆ = W.lie f (W.unpack v) := rfl

def evalMap : Y →ₗ[ℚ] Coefficients R J →ₗ[ℚ] W.Fiber :=
  W.extract.compr₂ W.unpack.symm.toLinearMap

lemma evalMap_apply (y : Y) (v : Coefficients R J) :
    W.unpack (W.evalMap y v) = W.extract y v := rfl

lemma evalMap_lie (y : Y) (f : Positive R ℚ) (v : Coefficients R J) :
    W.evalMap y ⁅f,v⁆ = ⁅f,W.evalMap y v⁆ := W.extract_lie f v y

end System

def packVec : Directions R J (Symbol R J) →ₗ[ℚ] Coefficients R J :=
  ∑ κ, (make κ).comp (LinearMap.proj κ)

lemma get_pack (v : Directions R J (Symbol R J)) (κ : Direction R J) :
    get κ (packVec v) = v κ := by
  rw [packVec,LinearMap.sum_apply,map_sum,Finset.sum_eq_single κ]
  · rw [LinearMap.comp_apply,get_make,ite_eq_left rfl];rfl
  · intro ν _ h
    rw [LinearMap.comp_apply,get_make,ite_eq_right h.symm]
  · simp

def right : Symbol R J →ₗ[ℚ] End ℚ (Coefficients R J) :=
  (regular R J).extract.compr₂ packVec

lemma get_right (p : Symbol R J) (v : Coefficients R J) (κ : Direction R J) :
    get κ (right p v) = (regular R J).eval p (get κ v) :=
  get_pack ((regular R J).extract p v) κ

lemma extract_right (p : Symbol R J) (v : Coefficients R J) :
    (regular R J).extract 1 (right p v) = (regular R J).extract p v := by
  funext κ
  rw [System.extract_apply,get_right,regular_eval,System.extract_apply]

lemma right_lie (p : Symbol R J) (f : Positive R ℚ) (v : Coefficients R J) :
    right p ⁅f,v⁆ = ⁅f,right p v⁆ := by
  apply get_injective
  intro κ
  have h : (regular R J).extract p ⁅f,v⁆ = (regular R J).extract 1 ⁅f,right p v⁆ := by
    rw [System.extract_lie,System.extract_lie,extract_right]
  have he := congrFun h κ
  rw [System.extract_apply,System.extract_apply,regular_eval] at he
  rw [get_right,he]

end HaefligerThurston.Pinned.Universal
