import HigherRealWeight
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Matrices of the actual symmetric action in orthonormal coordinates. -/

noncomputable section
namespace HaefligerThurston.HigherReal.Profile
open Module Matrix HaefligerThurston.Interpolation

variable {A L J : Type} [Fintype A] [DecidableEq A] (p : Profile A L J)
    (D : Type) [Fintype D]

def hilbert : Submodule ℝ (EuclideanSpace ℝ (A → D)) :=
  (p.symmetric D).comap (WithLp.linearEquiv 2 ℝ _).toLinearMap

abbrev Idx := Fin (finrank ℝ (p.hilbert D))

def basis := stdOrthonormalBasis ℝ (p.hilbert D)

def B : Matrix (A → D) (p.Idx D) ℝ :=
  of fun i j => (p.basis D j).val.ofLp i

lemma pairing (x y : p.hilbert D) :
    inner ℝ x y = x.val.ofLp ⬝ᵥ y.val.ofLp := by
  rw [Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  simp

lemma orthonormal : (p.B D)ᵀ * p.B D = 1 := by
  ext i j
  have e := (p.basis D).inner_eq_ite i j
  rw [pairing] at e
  rw [Matrix.one_apply]
  exact e

lemma isometry (v : p.Idx D → ℝ) : (p.B D)ᵀ *ᵥ p.B D *ᵥ v = v := by
  rw [mulVec_mulVec,orthonormal,one_mulVec]

variable {D}

lemma expansion {v : (A → D) → ℝ} (hv : v ∈ p.symmetric D) :
    p.B D *ᵥ (p.B D)ᵀ *ᵥ v = v := by
  let z : p.hilbert D := ⟨WithLp.toLp 2 v,hv⟩
  let L : p.hilbert D →ₗ[ℝ] ((A → D) → ℝ) :=
    (WithLp.linearEquiv 2 ℝ _).toLinearMap.comp (p.hilbert D).subtype
  have e := congrArg L ((p.basis D).sum_repr z)
  rw [map_sum] at e
  change _ = v at e
  refine Eq.trans ?_ e
  funext i
  rw [Finset.sum_apply, Matrix.mulVec,dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,OrthonormalBasis.repr_apply_apply,
    pairing,mul_comm]
  rfl

lemma symmetric_image (v : p.Idx D → ℝ) : p.B D *ᵥ v ∈ p.symmetric D := by
  intro w hw
  have h0 : (p.B D)ᵀ *ᵥ w = 0 := by
    funext j
    have hj : (p.basis D j).val.ofLp ∈ p.symmetric D := (p.basis D j).property
    exact hj w hw
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,h0,zero_dotProduct]

/-- Coordinates vanish precisely for the zero polynomial. This applies to
arbitrary arrays, including nonsymmetric choices of a monomial lift. -/
lemma kernel_iff (v : (A → D) → ℝ) : (p.B D)ᵀ *ᵥ v = 0 ↔ p.invisible v := by
  constructor
  · intro h y
    rw [← p.expansion (p.probe_symmetric y),dotProduct_comm,Matrix.dotProduct_mulVec,
      ←Matrix.mulVec_transpose,h,zero_dotProduct]
  · intro h
    funext j
    have hj : (p.basis D j).val.ofLp ∈ p.symmetric D := (p.basis D j).property
    exact hj v h

variable [DecidableEq D] [DecidableEq J]

def rep (s : Finset (Option J)) :
    Matrix D D ℝ →ₗ[ℝ] Matrix (p.Idx D) (p.Idx D) ℝ where
  toFun X := (p.B D)ᵀ * p.act s X * p.B D
  map_add' X Y := by simp only [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' t X := by simp only [map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

lemma rep_transpose (s : Finset (Option J)) (X : Matrix D D ℝ) :
    p.rep s Xᵀ = (p.rep s X)ᵀ := by
  simp only [rep,LinearMap.coe_mk,AddHom.coe_mk,act_transpose,transpose_mul,
    transpose_transpose,Matrix.mul_assoc]

lemma transfer (s : Finset (Option J)) (X : Matrix D D ℝ) (w : p.Idx D → ℝ) :
    p.B D *ᵥ (p.rep s X *ᵥ w) = p.act s X *ᵥ (p.B D *ᵥ w) := by
  simp only [rep,LinearMap.coe_mk,AddHom.coe_mk,←mulVec_mulVec]
  exact p.expansion (p.symmetric_act s X (p.symmetric_image w))

lemma transfer_matrix (s : Finset (Option J)) (X : Matrix D D ℝ) :
    p.B D * p.rep s X = p.act s X * p.B D := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [←mulVec_mulVec,←mulVec_mulVec]
  exact p.transfer s X _

lemma transfer_dual (s : Finset (Option J)) (X : Matrix D D ℝ) :
    (p.B D)ᵀ * p.act s X = p.rep s X * (p.B D)ᵀ := by
  have e := congrArg Matrix.transpose (p.transfer_matrix s Xᵀ).symm
  simpa only [transpose_mul,rep_transpose,act_transpose,transpose_transpose] using e

lemma rep_product (s t : Finset (Option J)) (X Y : Matrix D D ℝ) :
    p.rep s X * p.rep t Y = (p.B D)ᵀ * (p.act s X * p.act t Y) * p.B D := by
  rw [←Matrix.mul_assoc (p.B D)ᵀ,transfer_dual]
  change p.rep s X * ((p.B D)ᵀ * p.act t Y * p.B D) = _
  simp only [Matrix.mul_assoc]

lemma rep_lie (s : Finset (Option J)) (X Y : Matrix D D ℝ) :
    p.rep s (X*Y-Y*X) = p.rep s X * p.rep s Y - p.rep s Y * p.rep s X := by
  rw [rep_product,rep_product,←Matrix.sub_mul,←Matrix.mul_sub,←act_lie]
  rfl

lemma rep_commute {s t : Finset (Option J)} (h : Disjoint s t) (X Y : Matrix D D ℝ) :
    Commute (p.rep s X) (p.rep t Y) := by
  show p.rep s X * p.rep t Y = p.rep t Y * p.rep s X
  rw [rep_product,rep_product,(p.act_commute h X Y).eq]

lemma rep_union {s t : Finset (Option J)} (h : Disjoint s t) (X : Matrix D D ℝ) :
    p.rep (s ∪ t) X = p.rep s X + p.rep t X := by
  simp only [rep,LinearMap.coe_mk,AddHom.coe_mk,act_union p h,Matrix.mul_add,Matrix.add_mul]

def slots : Slots J D (p.Idx D) := fun i => p.rep {i}

lemma block_eq (s : Finset J) (X : Matrix D D ℝ) :
    block (family p.slots) s X = p.rep (s.map Function.Embedding.some) X := by
  induction s using Finset.induction_on with
  | empty => simp [block,rep,act_empty]
  | @insert i s hi ih =>
    have h : Disjoint {some i} (s.map Function.Embedding.some) := by simp [hi]
    rw [Finset.map_insert,show Function.Embedding.some i = some i from rfl,
      ←Finset.singleton_union (some i),rep_union p h,←ih]
    simp only [block,family,slots,Finset.sum_insert hi]

lemma fixed_eq (s : Finset J) (X : Matrix D D ℝ) :
    p.slots none X + block (family p.slots) s X =
      p.rep ({none} ∪ s.map Function.Embedding.some) X := by
  rw [block_eq,rep_union p (by simp)]
  rfl

variable [Fintype J] [Fintype L]

theorem separate_currents (h : p.Narrow D) (r : ℝ) (hr : 0 ≤ r) :
    CanSeparate (family (p.slots (D:=D))) (fun X => r*X.trace) := by
  refine currents_of_vectors _ _ (fun i j h => p.rep_commute (by simp [h]))
    (fun i => p.rep_lie {i}) (fun i => p.rep_transpose {i}) ?_ ?_
  · intro s v e
    simp only [fixed_eq] at e
    have hz := p.anchored h ({none} ∪ s.map Function.Embedding.some) (by simp) r hr
      (p.B D *ᵥ v) (p.symmetric_image v) (fun X => by rw [←transfer,e,mulVec_smul])
    rw [←p.isometry D v,hz,mulVec_zero]
  · intro s v e X
    simp only [block_eq] at e ⊢
    have hz := p.moving h (s.map Function.Embedding.some) (by simp)
      (p.B D *ᵥ v) (p.symmetric_image v) (fun Y hy => by rw [←transfer,e Y hy,mulVec_zero]) X
    rw [←p.isometry D (p.rep _ X *ᵥ v),transfer,hz,mulVec_zero]

end HaefligerThurston.HigherReal.Profile
