import HigherRealRough

/-! Constructing the independent Weyl actions on a finite external
tensor product. No spatial or Laurent scalar is moved between slots. -/

noncomputable section
namespace HaefligerThurston.Pinned.External
open Module Universal
open scoped TensorProduct

abbrev Tensor (I A : Type) [AddCommGroup A] [Module ℚ A] := ⨂[ℚ] _ : I, A
abbrev Single (R A : Type) [DecidableEq R] [AddCommGroup A] [Module ℚ A] :=
  System R (Fin 0) A

variable {A I R J : Type} [AddCommGroup A] [Module ℚ A] [DecidableEq I]

def place (i : I) (u : End ℚ A) : End ℚ (Tensor I A) :=
  PiTensorProduct.map (fun j => if j=i then u else LinearMap.id)

lemma place_tprod (i : I) (u : End ℚ A) (f : I → A) :
    place i u (PiTensorProduct.tprod ℚ f) =
      PiTensorProduct.tprod ℚ (Function.update f i (u (f i))) := by
  rw [place,PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases h : j=i <;> simp [h]

def oneSlot (i : I) : End ℚ A →ₐ[ℚ] End ℚ (Tensor I A) where
  toFun u := place i u
  map_one' := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [LinearMap.compMultilinearMap_apply,place_tprod,End.one_apply,Function.update_eq_self]
  map_mul' u v := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [LinearMap.compMultilinearMap_apply,End.mul_apply,place_tprod,Function.update_self,
      Function.update_idem]
  map_zero' := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [LinearMap.compMultilinearMap_apply,place_tprod,LinearMap.zero_apply,
      MultilinearMap.map_update_zero]
  map_add' u v := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [LinearMap.compMultilinearMap_apply,LinearMap.add_apply,place_tprod,
      MultilinearMap.map_update_add]
  commutes' r := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [LinearMap.compMultilinearMap_apply,place_tprod,Module.algebraMap_end_apply,
      MultilinearMap.map_update_smul,Function.update_eq_self]

lemma slot_tprod (i : I) (u : End ℚ A) (f : I → A) :
    oneSlot i u (PiTensorProduct.tprod ℚ f) =
      PiTensorProduct.tprod ℚ (Function.update f i (u (f i))) := place_tprod _ _ _

lemma slot_commute {i j : I} (h : i ≠ j) (u v : End ℚ A) :
    Commute (oneSlot i u) (oneSlot j v) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro f
  simp only [LinearMap.compMultilinearMap_apply,End.mul_apply,slot_tprod,
    Function.update_of_ne h,Function.update_of_ne h.symm,Function.update_comm h]

lemma slots_commute (i j : I) {u v : End ℚ A} (h : Commute u v) :
    Commute (oneSlot i u) (oneSlot j v) := by
  by_cases e : i=j
  · subst j;exact h.map _
  · exact slot_commute e _ _

variable [DecidableEq R] [DecidableEq J] (W : Single R A)

def copies (J : Type) [DecidableEq J] : System R J (Tensor (Option J) A) where
  X i := oneSlot i.1 (W.X (none,i.2))
  D i := oneSlot i.1 (W.D (none,i.2))
  T c := Units.map (oneSlot c).toMonoidHom (W.T none)
  XX i j := slots_commute _ _ (W.XX _ _)
  DD i j := slots_commute _ _ (W.DD _ _)
  TT c d := slots_commute _ _ (W.TT _ _)
  XT i c := slots_commute _ _ (W.XT _ _)
  DT i c := slots_commute _ _ (W.DT _ _)
  DX i j := by
    obtain ⟨c,a⟩ := i
    obtain ⟨d,b⟩ := j
    dsimp only
    by_cases h : c=d
    · subst d
      rw [←map_mul,←map_mul,←map_sub,W.DX]
      by_cases e : a=b <;> simp [e]
    · rw [(slot_commute h _ _).eq,sub_self]
      simp [h]

lemma copies_poly (c : Option J) (p : Scalar R ℚ) :
    (copies W J).poly c p = oneSlot c (W.poly none p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have h : ∀ {T U : Type} [AddCommGroup T] [Module ℚ T] [DecidableEq U]
        (Z : System R U T) (c : Option U),
        Z.poly c (MvPolynomial.C r) = algebraMap ℚ (End ℚ T) r :=
      fun _ _ => AlgHom.commutes _ _
    rw [h,h,AlgHom.commutes]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp,System.poly_X,System.poly_X]
    cases i <;> rfl

lemma copies_D (c : Option J) (a : R) :
    (copies W J).D (c,a) = oneSlot c (W.D (none,a)) := rfl
lemma copies_X (c : Option J) (a : R) :
    (copies W J).X (c,a) = oneSlot c (W.X (none,a)) := rfl
lemma copies_T (c : Option J) :
    ((copies W J).T c : End ℚ (Tensor (Option J) A)) = oneSlot c (W.T none) := rfl
lemma copies_inv (c : Option J) :
    (↑((copies W J).T c)⁻¹ : End ℚ (Tensor (Option J) A)) = oneSlot c (↑(W.T none)⁻¹) := rfl

end HaefligerThurston.Pinned.External
