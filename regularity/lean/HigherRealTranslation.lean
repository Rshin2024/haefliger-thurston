import HigherRealUnpinned
import HigherRealChangeExact
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Translating the rational positive polynomial letters over the larger
coefficient ring. The change of variables is x ↦ x+s, leaving t fixed.
Its extension admits an explicit left inverse and spans all letters. -/
noncomputable section
namespace HaefligerThurston.Pinned.Positive
open Module MvPolynomial
open scoped TensorProduct

variable {R A : Type} [CommRing A] [Algebra ℚ A] (s : R → A)

def shift : Scalar R A →ₐ[A] Scalar R A :=
  aeval fun j => match j with
    | none => X none
    | some a => X (some a) + C (s a)

omit [Algebra ℚ A] in
lemma unshift (p : Scalar R A) : shift (-s) (shift s p) = p := by
  have he : (shift (-s)).comp (shift s) = AlgHom.id A (Scalar R A) := by
    ext j
    cases j <;> simp [shift]
  exact DFunLike.congr_fun he p

omit [Algebra ℚ A] in
lemma shift_partial (a : R) (p : Scalar R A) :
    pderiv (some a) (shift s p) = shift s (pderiv (some a) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [shift]
  | add _ _ h k => simp only [map_add,h,k]
  | mul_X p x hp =>
    have e : pderiv (some a) (shift s (X x)) = shift s (pderiv (some a) (X x)) := by
      cases x with
      | none => simp [shift]
      | some b =>
        by_cases h : a=b
        · subst b;simp [shift]
        · simp [shift,h]
    rw [map_mul,pderiv_mul,hp,e,pderiv_mul,map_add,map_mul,map_mul]

def changeRing : Scalar R ℚ →ₐ[ℚ] Scalar R A :=
  mapAlgHom (σ:=Option R) (Algebra.ofId ℚ A)

def substitute : Scalar R ℚ →ₐ[ℚ] Scalar R A :=
  ((shift s).restrictScalars ℚ).comp changeRing

lemma substitute_apply (p : Scalar R ℚ) :
    substitute s p = shift s (map (algebraMap ℚ A) p) := rfl

lemma substitute_partial (a : R) (p : Scalar R ℚ) :
    pderiv (some a) (substitute s p) = substitute s (pderiv (some a) p) := by
  rw [substitute_apply,shift_partial,pderiv_map,substitute_apply]

def eraseTime (R A : Type) [CommRing A] : Scalar R A →ₐ[A] Scalar R A :=
  (rename some).comp (atTime 0)

omit [Algebra ℚ A] in
lemma erase_C (c : A) : eraseTime R A (C c) = C c := AlgHom.commutes _ _

omit [Algebra ℚ A] in
lemma erase_X (j : Option R) : eraseTime R A (X j) = if j.isSome then X j else 0 := by
  cases j <;> simp [eraseTime,atTime]

lemma erase_substitute (p : Scalar R ℚ) :
    eraseTime R A (substitute s p) = substitute s (eraseTime R ℚ p) := by
  have e : ((eraseTime R A).restrictScalars ℚ).comp (substitute s) =
      (substitute s).comp (eraseTime R ℚ) := by
    ext j
    cases j <;> simp [substitute_apply,shift,erase_X]
  exact DFunLike.congr_fun e p

lemma sub_positive (p : Scalar R ℚ) :
    positive (substitute s p) = substitute s (positive p) := by
  change substitute s p - eraseTime R A (substitute s p) = substitute s (p - eraseTime R ℚ p)
  rw [erase_substitute,map_sub]

lemma letter_positive (f : Positive R ℚ) (a : R) :
    atTime 0 (substitute s (f.val a)) = 0 := by
  have h := sub_positive s (f.val a)
  rw [positive_apply (f.val a),f.time,map_zero,sub_zero] at h
  exact h ▸ positive_time (substitute s (f.val a))

def letter : Positive R ℚ →ₗ[ℚ] Positive R A where
  toFun f := ⟨fun a => substitute s (f.val a),(positive_iff _).mpr (letter_positive s f)⟩
  map_add' f g := Subtype.ext (funext fun a => map_add (substitute s) (f.val a) (g.val a))
  map_smul' c f := Subtype.ext (funext fun a => map_smul (substitute s) c (f.val a))

lemma letter_apply (f : Positive R ℚ) (a : R) :
    (letter s f).val a = substitute s (f.val a) := rfl

lemma letter_bracket [Fintype R] (f g : Positive R ℚ) :
    letter s ⁅f,g⁆ = ⁅letter s f,letter s g⁆ := by
  apply Subtype.ext
  funext a
  simp only [letter_apply,K.bracket,br,transport,map_sub,map_sum,map_mul,substitute_partial]

variable [DecidableEq R]

def axis (A : Type) [CommRing A] (a : R) : Scalar R A →ₗ[A] Positive R A where
  toFun p := ⟨fun b => if a=b then positive p else 0,(positive_iff _).mpr
    (fun b => by split;exact positive_time _;exact map_zero _)⟩
  map_add' p q := by
    apply Subtype.ext;funext b
    simp only [Submodule.coe_add,Pi.add_apply,map_add]
    split <;> simp
  map_smul' c p := by
    apply Subtype.ext;funext b
    simp only [Submodule.coe_smul,Pi.smul_apply,map_smul,RingHom.id_apply]
    split <;> simp

lemma letter_axis (a : R) (p : Scalar R ℚ) :
    letter s (axis ℚ a p) = axis A a (substitute s p) := by
  apply Subtype.ext
  funext b
  rw [letter_apply]
  change substitute s (if a=b then positive p else 0) = if a=b then positive (substitute s p) else 0
  split
  · rw [sub_positive]
  · rw [map_zero]

variable [Fintype R]

omit [Algebra ℚ A] in
lemma axes (f : Positive R A) : (∑ a, axis A a (f.val a)) = f := by
  apply Subtype.ext;funext b
  rw [Submodule.coe_sum,Finset.sum_apply]
  simp [axis,positive_apply,K.time]

def split :
    Positive R A →ₗ[A] A ⊗[ℚ] Positive R ℚ :=
  ∑ a, (LinearMap.baseChange A (axis ℚ a)).comp
    ((algebraTensorAlgEquiv ℚ A).symm.toLinearMap.comp
      ((shift (-s)).toLinearMap.comp ((LinearMap.proj a).comp (pinned R (0:A)).subtype)))

lemma split_letter (f : Positive R ℚ) :
    split s (letter s f) = (1:A) ⊗ₜ[ℚ] f := by
  simp only [split,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    Submodule.subtype_apply,AlgHom.toLinearMap_apply,AlgEquiv.toLinearMap_apply,
    letter_apply,substitute_apply,unshift,algebraTensorAlgEquiv_symm_map,
    LinearMap.baseChange_tmul]
  rw [←TensorProduct.tmul_sum,axes]

lemma span : Submodule.span A (Set.range (letter s)) = ⊤ := by
  let U := Submodule.span A (Set.range (letter s))
  have he (a : R) (p : Scalar R A) : axis A a (shift s p) ∈ U := by
    obtain ⟨t,rfl⟩ := (algebraTensorAlgEquiv (σ:=Option R) ℚ A).surjective p
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add _ _ h k => simp only [map_add];exact U.add_mem h k
    | tmul c p =>
      rw [algebraTensorAlgEquiv_tmul,map_smul,map_smul,←substitute_apply,←letter_axis]
      exact U.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  apply top_unique
  intro f _
  rw [←axes f]
  refine U.sum_mem fun a _ => ?_
  have h := unshift (-s) (f.val a)
  rw [neg_neg] at h
  exact h ▸ he a (shift (-s) (f.val a))

end HaefligerThurston.Pinned.Positive
