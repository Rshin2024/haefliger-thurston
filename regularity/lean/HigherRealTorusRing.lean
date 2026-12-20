import HigherRealTorusPartition

/-! The actual differential algebra of jet polynomials. Integer
translations act on the smooth coefficients and fix formal jets. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Smooth Prefix.Phase MvPolynomial

abbrev Vars (ι J : Type) := Jets.Variables ι J
abbrev A (ι J : Type) [Fintype ι] := MvPolynomial (Vars ι J) (Fun ι)
abbrev D (ι J : Type) [Fintype ι] [DecidableEq ι] := Jets.chart (Smooth.chart ι) J

variable {ι J : Type} [Fintype ι] {b : Frame ι}

def shiftSmooth (v : Space ι) : Fun ι →+* Fun ι where
  toFun f := ⟨fun x => f.val (v+x),(smooth f).comp (contDiff_const.add contDiff_id)⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def shift (v : Space ι) : A ι J →+* A ι J := MvPolynomial.map (shiftSmooth v)

lemma shift_coeff (v : Space ι) (f : A ι J) (m : Vars ι J →₀ ℕ) :
    coeff m (shift v f) = shiftSmooth v (coeff m f) := coeff_map _ _ _

lemma shift_C (v : Space ι) (f : Fun ι) :
    shift v (C f : A ι J) = C (shiftSmooth v f) := map_C _ _
lemma shift_X (v : Space ι) (x : Vars ι J) :
    shift v (X x : A ι J) = X x := map_X _ _

def Fixed (b : Frame ι) (f : A ι J) : Prop := ∀ v : Lattice b, shift v.val f = f

lemma fixed_iff (f : A ι J) :
    Fixed b f ↔ ∀ m, Periodic b (coeff m f).val := by
  constructor
  · intro h m v x
    have e := congrArg (coeff m) (h v)
    rw [shift_coeff] at e
    exact congrArg (fun u : Fun ι => u.val x) e
  · intro h v
    apply MvPolynomial.ext
    intro m;rw [shift_coeff]
    exact Subtype.ext (funext fun x => h m v x)

lemma Fixed.mul {f g : A ι J} (h : Fixed b f) (k : Fixed b g) : Fixed b (f*g) :=
  fun v => by rw [map_mul,h v,k v]

lemma Fixed.scalar {f : Fun ι} (h : Periodic b f.val) : Fixed b (C f : A ι J) := by
  intro v
  rw [shift_C,show shiftSmooth v.val f = f from Subtype.ext (funext (h v))]

lemma Fixed.var (i : Vars ι J) : Fixed b (X i : A ι J) := fun _ => shift_X _ _

def fields (b : Frame ι) (J : Type) : Submodule ℚ (ι → A ι J) where
  carrier := {X | ∀ i, Fixed b (X i)}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun h k i v => by rw [Pi.add_apply,map_add,h i v,k i v]
  smul_mem' := by
    intro a f h i
    apply (fixed_iff _).mpr
    intro m v x
    rw [Pi.smul_apply,coeff_smul]
    exact congrArg (a • ·) (((fixed_iff _).mp (h i)) m v x)

def spread (u : Fun ι →ₗ[ℚ] Fun ι) : A ι J →ₗ[ℚ] A ι J where
  toFun := AddMonoidAlgebra.map u.toAddMonoidHom
  map_add' := by
    intro f g
    apply MvPolynomial.ext
    intro m
    simp only [coeff_addMonoidAlgebraMap,coeff_add,map_add]
  map_smul' := by
    intro c f
    apply MvPolynomial.ext
    intro m
    simp only [coeff_addMonoidAlgebraMap,coeff_smul,LinearMap.toAddMonoidHom_coe,
      RingHom.id_apply,map_smul]

lemma spread_coeff (u : Fun ι →ₗ[ℚ] Fun ι) (f : A ι J) (m : Vars ι J →₀ ℕ) :
    coeff m (spread u f) = u (coeff m f) := coeff_addMonoidAlgebraMap _ _ _

variable [DecidableEq ι]

lemma shift_diff (v : Space ι) (i : ι) (f : Fun ι) :
    shiftSmooth v ((Smooth.chart ι).d i f) = (Smooth.chart ι).d i (shiftSmooth v f) := by
  apply Subtype.ext;funext x
  have hx : HasFDerivAt (fun y => v + y) (ContinuousLinearMap.id ℝ (Space ι)) x :=
    (hasFDerivAt_id x).const_add _
  have he := (Smooth.diff f (v+x)).hasFDerivAt.comp (f:=fun y => v+y) x hx
  rw [ContinuousLinearMap.comp_id] at he
  exact congrArg (fun T : Space ι →L[ℝ] ℝ => T (unit i)) he.fderiv.symm

lemma shift_d (v : Space ι) (i : ι) (f : A ι J) :
    shift v ((D ι J).d i f) = (D ι J).d i (shift v f) := by
  change shift v (Jets.extend ((Smooth.chart ι).d i) (Jets.shift i) f) =
    Jets.extend _ (Jets.shift i) (shift v f)
  induction f using MvPolynomial.induction_on with
  | C c => rw [Jets.extend_C,shift_C,shift_C,Jets.extend_C,shift_diff]
  | add _ _ h k => simp only [map_add,h,k]
  | mul_X _ x h =>
    simp only [map_mul,shift_X,Derivation.leibniz,smul_eq_mul,map_add,Jets.extend_X,h]

lemma Fixed.deriv {f : A ι J} (h : Fixed b f) (i : ι) : Fixed b ((D ι J).d i f) :=
  fun v => by rw [shift_d,h]

lemma fields_closed {X Y : ι → A ι J} (h : X ∈ fields b J) (k : Y ∈ fields b J) :
    vfBracket (D ι J) X Y ∈ fields b J := by
  intro i v
  simp only [vfBracket,act,map_sub,map_sum,map_mul,shift_d,h _ v,k _ v]

end HaefligerThurston.TorusJets
