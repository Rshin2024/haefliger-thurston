import HigherRealPacking

/-! The image of direction-tagged scalar symbols in the actual
coefficient module. The Euler test is checked on each marker product. -/

noncomputable section
namespace HaefligerThurston.Pinned.Pack
open Module MvPolynomial Universal
open scoped TensorProduct

variable {R J A : Type} [CommRing A] [Fintype J] [DecidableEq J] [DecidableEq R]

lemma marker_change (κ : Direction R J) (c : Option J) (a b : R) :
    X (m c a) * pderiv (m c b) (marker κ : Coeff R J A) =
      if b=κ c then marker (Function.update κ c a) else 0 := by
  rw [marker,HigherReal.deriv_prod,Finset.sum_eq_single c]
  · by_cases h : b=κ c
    · subst b
      rw [pderiv_X_self,mul_one,ite_eq_left rfl,marker,
        ←Finset.prod_erase_mul _ (fun z => X (m z ((Function.update κ c a) z)))
          (Finset.mem_univ c),Function.update_self,mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    · rw [pderiv_X_of_ne (show m c (κ c) ≠ m c b by simp [m,Ne.symm h]),mul_zero,
        mul_zero,ite_eq_right h]
  · intro j _ hj
    rw [pderiv_X_of_ne (show m j (κ j) ≠ m c b by simp [m,hj]),mul_zero]
  · simp

variable [Fintype R] (τ : Option J → Aˣ)

lemma marker_mem (κ : Direction R J) : (marker κ : Coeff R J A) ∈ Marked R τ := by
  intro c
  simp only [euler,LinearMap.sum_apply,Op.unit,End.mul_apply,Op.M_apply,Op.D_apply,marker_change]
  rw [Finset.sum_eq_single (κ c)]
  · rw [ite_eq_left rfl,Function.update_eq_self]
  · intro a _ ha;rw [ite_eq_right ha]
  · simp

def forget : Raised R τ →ₗ[A] P R J A :=
  TensorProduct.map LinearMap.id (Marked R τ).subtype

def retract : P R J A →ₗ[A] Raised R τ :=
  TensorProduct.map LinearMap.id (Marked.project τ)

omit [DecidableEq J] [DecidableEq R] [Fintype J] in
lemma forget_pair (p : MvPolynomial R A) (v : Marked R τ) :
    forget τ (p ⊗ₜ[A] v) = p ⊗ₜ[A] v.val := by
  rw [forget,TensorProduct.map_tmul,LinearMap.id_apply,Submodule.subtype_apply]

omit [DecidableEq J] [DecidableEq R] in
lemma recover [IsDomain A] [CharZero A] (v : Raised R τ) : retract τ (forget τ v) = v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,h,k]
  | tmul p v => rw [forget_pair,retract,TensorProduct.map_tmul,LinearMap.id_apply,
      Marked.project_fixed]

omit [DecidableEq J] [DecidableEq R] [Fintype J] in
lemma pair_mem (p : MvPolynomial R A) {v : Coeff R J A} (hv : v ∈ Marked R τ) :
    p ⊗ₜ[A] v ∈ LinearMap.range (forget τ) :=
  ⟨p ⊗ₜ[A] (⟨v,hv⟩ : Marked R τ),forget_pair _ _ _⟩

omit [DecidableEq J] [DecidableEq R] [Fintype J] in
lemma left_mem (q : MvPolynomial R A) {v : P R J A} (hv : v ∈ LinearMap.range (forget τ)) :
    eta (R:=R) (J:=J) (A:=A) q * v ∈ LinearMap.range (forget τ) := by
  obtain ⟨x,rfl⟩ := hv
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,mul_zero];exact Submodule.zero_mem _
  | add _ _ h k => rw [map_add,mul_add];exact Submodule.add_mem _ h k
  | tmul p w =>
    rw [forget_pair,eta_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
    exact pair_mem _ _ w.property

omit [DecidableEq J] [DecidableEq R] [Fintype J] in
lemma right_mem (b : CoeffVar R J) (hb : ∀ c a, m c a ≠ b)
    {v : P R J A} (hv : v ∈ LinearMap.range (forget τ)) :
    base (R:=R) (J:=J) (A:=A) (X b) * v ∈ LinearMap.range (forget τ) := by
  obtain ⟨x,rfl⟩ := hv
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,mul_zero];exact Submodule.zero_mem _
  | add _ _ h k => rw [map_add,mul_add];exact Submodule.add_mem _ h k
  | tmul p w =>
    rw [forget_pair,base_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
    apply pair_mem
    intro c
    have hc : Commute (euler c : Ops R J A) (Op.M b) :=
      Commute.sum_left _ _ _ fun a _ => Op.unit_M (hb c a)
    change euler c (Op.M b w.val) = _
    rw [←End.mul_apply,hc.eq,End.mul_apply,w.property c]
    rfl

omit [DecidableEq J] [DecidableEq R] [Fintype J] in
lemma input_mem (q : B R J A) {v : P R J A} (hv : v ∈ LinearMap.range (forget τ)) :
    input (R:=R) (J:=J) (A:=A) q * v ∈ LinearMap.range (forget τ) := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [input_C,←Algebra.smul_def];exact Submodule.smul_mem _ _ hv
  | add _ _ h k => rw [map_add,add_mul];exact Submodule.add_mem _ h k
  | mul_X p b h =>
    obtain ⟨c,a⟩ := b
    rw [mul_comm p,map_mul,mul_assoc,input_X]
    exact right_mem _ _ (fun _ _ => by simp [m,y]) h

lemma tagged_mem (κ : Direction R J) (q : H R J A) :
    embed (R:=R) (J:=J) (A:=A) q * tag κ ∈ LinearMap.range (forget τ) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [embed_C,tag,base_apply]
    exact input_mem _ _ (pair_mem _ _ (marker_mem _ _))
  | add _ _ h k => rw [map_add,add_mul];exact Submodule.add_mem _ h k
  | mul_X p b h =>
    rw [mul_comm p,map_mul,mul_assoc,embed_X]
    rcases b with ⟨_|c,a⟩
    · rw [symbol];exact left_mem _ _ h
    · rw [symbol];exact right_mem _ _ (fun _ _ => by simp [m,u]) h

def bare (κ : Direction R J) : H R J A →ₗ[A] Raised R τ :=
  (retract τ).comp ((LinearMap.mulRight A (tag κ)).comp embed.toLinearMap)

def component (κ : Direction R J) : Raised R τ →ₗ[A] H R J A :=
  (read κ (A:=A)).toLinearMap.comp (forget τ)

variable [CharZero A] [IsDomain A]

lemma forget_bare (κ : Direction R J) (p : H R J A) :
    forget τ (bare τ κ p) = embed (R:=R) (J:=J) (A:=A) p * tag κ := by
  obtain ⟨v,hv⟩ := tagged_mem τ κ p
  rw [bare,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply,←hv,recover]

lemma component_bare (κ ν : Direction R J) (p : H R J A) :
    component τ κ (bare τ ν p) = if κ=ν then p else 0 := by
  rw [component,LinearMap.comp_apply,forget_bare,AlgHom.toLinearMap_apply,map_mul,
    read_embed,read_tag]
  split <;> simp

end HaefligerThurston.Pinned.Pack
