import HigherRealTensorOps

/-! Individual vector-field slots give the diagonal polynomial-current
action on a tensor of coefficient tuples. -/

noncomputable section
namespace HaefligerThurston.Pinned.External
open Module MvPolynomial Universal Pack
open scoped TensorProduct

variable {R J A : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    [AddCommGroup A] [Module ℚ A] (W : Single R A)

def args {I : Type} (x : I → R → A) (κ : I → R) : I → A := fun c => x c (κ c)

omit [Fintype R] [DecidableEq R] [AddCommGroup A] [Module ℚ A] in
lemma args_update {I : Type} [DecidableEq I] (x : I → R → A) (κ : I → R) (c : I) (y : R → A) :
    args (Function.update x c y) κ = Function.update (args x κ) c (y (κ c)) := by
  funext i
  by_cases h : i=c <;> simp [args,h]

omit [Fintype R] [DecidableEq R] [AddCommGroup A] [Module ℚ A] in
lemma args_slot {I : Type} [DecidableEq I] (x : I → R → A) (κ : I → R) (c : I) (a : R) :
    args x (Function.update κ c a) = Function.update (args x κ) c (x c a) := by
  funext i
  by_cases h : i=c <;> simp [args,h]

def tuple (J : Type) [Fintype J] [DecidableEq J] :
    MultilinearMap ℚ (fun _ : Option J => R → A) (copies W J).Fiber where
  toFun x := (copies W J).unpack.symm (fun κ => PiTensorProduct.tprod ℚ (args x κ))
  map_update_add' := by
    intro _ x i a b
    rw [←map_add]
    congr 1
    funext κ
    simp only [Pi.add_apply,args_update,MultilinearMap.map_update_add]
  map_update_smul' := by
    intro _ x i r a
    rw [←map_smul]
    congr 1
    funext κ
    simp only [Pi.smul_apply,args_update,MultilinearMap.map_update_smul]

omit [Fintype R] in
lemma tuple_apply (x : Option J → R → A) (κ : Direction R J) :
    (copies W J).unpack (tuple W J x) κ = PiTensorProduct.tprod ℚ (args x κ) :=
  congrFun ((copies W J).unpack.apply_symm_apply _) κ

omit [Fintype R] in
lemma tuple_single (κ : Direction R J) (y : Option J → A) :
    (copies W J).unpack (tuple W J (fun c => Pi.single (κ c) (y c))) =
      Pi.single κ (PiTensorProduct.tprod ℚ y) := by
  funext ν
  rw [tuple_apply,Pi.single_apply]
  by_cases h : ν=κ
  · subst ν;rw [ite_eq_left rfl]
    congr 1
    funext c
    simp [args]
  · rw [ite_eq_right h]
    obtain ⟨c,hc⟩ := Function.ne_iff.mp h
    exact MultilinearMap.map_coord_zero _ c (by simp [args,hc])

lemma tuple_induction {P : (copies W J).Fiber → Prop}
    (pure : ∀ x, P (tuple W J x))
    (add : ∀ u v, P u → P v → P (u+v)) (smul : ∀ c : ℚ, ∀ v, P v → P (c • v))
    (v : (copies W J).Fiber) : P v := by
  let incl := fun κ : Direction R J =>
    (copies W J).unpack.symm.toLinearMap.comp (LinearMap.single ℚ _ κ)
  have h (κ : Direction R J) (t : Tensor (Option J) A) : P (incl κ t) := by
    induction t using PiTensorProduct.induction_on with
    | add x y hx hy => rw [map_add];exact add _ _ hx hy
    | smul_tprod c x =>
      rw [map_smul]
      apply smul
      have e : incl κ (PiTensorProduct.tprod ℚ x) =
          tuple W J (fun j => Pi.single (κ j) (x j)) := by
        apply (copies W J).unpack.injective
        rw [tuple_single]
        exact (copies W J).unpack.apply_symm_apply _
      rw [e]
      exact pure _
  have hv : v = ∑ κ, incl κ ((copies W J).unpack v κ) := by
    apply (copies W J).unpack.injective
    rw [map_sum]
    funext κ
    rw [Finset.sum_apply]
    have hh (ν : Direction R J) (z : Tensor (Option J) A) :
        (copies W J).unpack (incl ν z) = Pi.single ν z := (copies W J).unpack.apply_symm_apply _
    simp only [hh,Fintype.sum_pi_single]
  rw [hv]
  have hz : P 0 := by simpa using smul 0 _ (pure (fun _ => 0))
  exact Finset.sum_induction _ _ add hz (fun _ _ => h _ _)

/-- Polynomial vector-field action on one field coefficient tuple. -/
def fieldAction (f : Positive R ℚ) (v : R → A) (i : R) :=
  (∑ a, W.poly none (f.val a) (W.D (none,a) (v i))) -
  ∑ a, W.poly none (pderiv (some a) (f.val i)) (v a)

lemma cell_tuple (f : Positive R ℚ) (x : Option J → R → A) (c : Option J)
    (κ : Direction R J) :
    (copies W J).inCell c f ((copies W J).unpack (tuple W J x)) κ =
    (copies W J).unpack (tuple W J (Function.update x c (fieldAction W f (x c)))) κ := by
  simp only [System.inCell,tuple_apply,args_update,fieldAction,MultilinearMap.map_update_sub,
    MultilinearMap.map_update_sum,copies_poly,copies_D,slot_tprod,args_slot,
    Function.update_self,Function.update_idem]
  rfl

lemma tuple_action (f : Positive R ℚ) (x : Option J → R → A) :
    ⁅f,tuple W J x⁆ =
      ∑ c, tuple W J (Function.update x c (fieldAction W f (x c))) := by
  apply (copies W J).unpack.injective
  rw [System.unpack_lie,map_sum]
  funext κ
  rw [System.lie,Finset.sum_apply]
  exact Finset.sum_congr rfl fun c _ => cell_tuple W _ _ c κ

end HaefligerThurston.Pinned.External
