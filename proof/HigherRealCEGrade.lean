import HigherRealCE

/-! The homogeneous exterior pieces and their actual cycles and boundaries. -/
noncomputable section
namespace HaefligerThurston.Pinned.CE
open ExteriorAlgebra Module
open scoped TensorProduct

variable {A L V : Type} [CommRing A] [LieRing L] [LieAlgebra A L]
    [AddCommGroup V] [Module A V] {i : ℕ}

def pure (A : Type) [CommRing A] [LieAlgebra A L] [Module A V]
    (f : Fin i → L) (v : V) : Chains A L V := ιMulti A i f ⊗ₜ[A] v

def grade (A L V : Type) [CommRing A] [LieRing L] [LieAlgebra A L]
    [AddCommGroup V] [Module A V] (i : ℕ) : Submodule A (Chains A L V) :=
  Submodule.span A {w | ∃ f : Fin i → L, ∃ v : V, pure A f v = w}

lemma pure_mem (f : Fin i → L) (v : V) : pure A f v ∈ grade A L V i :=
  Submodule.subset_span ⟨f,v,rfl⟩

lemma pure_succ (f : Fin (i+1) → L) (v : V) :
    pure A f v = front (f 0) (pure A (Matrix.vecTail f) v) := by
  rw [pure,pure,ιMulti_succ_apply,front_tmul]

lemma front_pure (x : L) (f : Fin i → L) (v : V) :
    front x (pure A f v) = pure A (Matrix.vecCons x f) v := by
  rw [pure_succ]
  simp

lemma front_mem (x : L) {w : Chains A L V} (h : w ∈ grade A L V i) :
    front x w ∈ grade A L V (i+1) := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨f,v,rfl⟩ := h;rw [front_pure];exact pure_mem _ _
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul a _ _ h => rw [map_smul];exact Submodule.smul_mem _ a h

lemma changeCoeff_pure (u : End A V) (f : Fin i → L) (v : V) :
    changeCoeff L u (pure A f v) = pure A f (u v) := changeCoeff_tmul _ _ _

lemma changeCoeff_mem (u : End A V) {w : Chains A L V} (h : w ∈ grade A L V i) :
    changeCoeff L u w ∈ grade A L V i := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨f,v,rfl⟩ := h;rw [changeCoeff_pure];exact pure_mem _ _
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul a _ _ h => rw [map_smul];exact Submodule.smul_mem _ a h

lemma act_wedge (x : L) (f : Fin i → L) :
    act x (ιMulti A i f) = ∑ j, ιMulti A i (Function.update f j ⁅x,f j⁆) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ht (j : Fin i) : Matrix.vecTail (Function.update f j.succ ⁅x,f j.succ⁆) =
        Function.update (Matrix.vecTail f) j ⁅x,Matrix.vecTail f j⁆ := by
      funext k
      by_cases h : k=j
      · subst k;simp [Matrix.vecTail]
      · simp [Matrix.vecTail,h]
    have h0 : Matrix.vecTail (Function.update f 0 ⁅x,f 0⁆) = Matrix.vecTail f := by
      funext j
      simp [Matrix.vecTail]
    rw [ιMulti_succ_apply,act_cons,ih,Fin.sum_univ_succ,ιMulti_succ_apply,h0,
      Function.update_self,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [ιMulti_succ_apply,ht,Function.update_of_ne
      (Fin.succ_ne_zero j).symm]

variable [LieRingModule L V] [LieModule A L V]

lemma diag_pure (x : L) (f : Fin i → L) (v : V) :
    diag x (pure A f v) =
      (∑ j, pure A (Function.update f j ⁅x,f j⁆) v) + pure A f ⁅x,v⁆ := by
  unfold pure
  rw [diag_tmul,act_wedge,TensorProduct.sum_tmul]
  rfl

lemma diag_pure_mem (x : L) (f : Fin i → L) (v : V) :
    diag x (pure A f v) ∈ grade A L V i := by
  rw [diag_pure]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun _ _ => pure_mem _ _) (pure_mem _ _)

lemma boundary_pure_mem (f : Fin (i+1) → L) (v : V) :
    boundary (pure A f v) ∈ grade A L V i := by
  induction i with
  | zero =>
    rw [pure_succ,cartan]
    have h : boundary (pure A (Matrix.vecTail f) v) = 0 := by
      simpa [pure] using boundary_scalar (L:=L) (1:A) v
    rw [h,map_zero,sub_zero]
    exact diag_pure_mem _ _ _
  | succ i ih =>
    rw [pure_succ,cartan]
    exact Submodule.sub_mem _ (diag_pure_mem _ _ _) (front_mem _ (ih _))

lemma boundary_mem {w : Chains A L V} (h : w ∈ grade A L V (i+1)) :
    boundary w ∈ grade A L V i := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨f,v,rfl⟩ := h;exact boundary_pure_mem _ _
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul a _ _ h => rw [map_smul];exact Submodule.smul_mem _ a h

def cycles (A L V : Type) [CommRing A] [LieRing L] [LieAlgebra A L]
    [AddCommGroup V] [Module A V] [LieRingModule L V] [LieModule A L V]
    (i : ℕ) : Submodule A (Chains A L V) :=
  grade A L V i ⊓ LinearMap.ker boundary

def boundaries (A L V : Type) [CommRing A] [LieRing L] [LieAlgebra A L]
    [AddCommGroup V] [Module A V] [LieRingModule L V] [LieModule A L V]
    (i : ℕ) : Submodule A (Chains A L V) :=
  (grade A L V (i+1)).map boundary

lemma chain : boundaries A L V i ≤ cycles A L V i := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨boundary_mem hv,square v⟩

lemma cycles_change (u : End A V) (hu : ∀ x : L, ∀ v : V, u ⁅x,v⁆ = ⁅x,u v⁆)
    {w : Chains A L V} (h : w ∈ cycles A L V i) : changeCoeff L u w ∈ cycles A L V i := by
  refine ⟨changeCoeff_mem _ h.1,?_⟩
  change boundary (changeCoeff L u w) = 0
  rw [←changeCoeff_boundary _ hu,LinearMap.mem_ker.mp h.2,map_zero]

lemma boundaries_change (u : End A V) (hu : ∀ x : L, ∀ v : V, u ⁅x,v⁆ = ⁅x,u v⁆)
    {w : Chains A L V} (h : w ∈ boundaries A L V i) : changeCoeff L u w ∈ boundaries A L V i := by
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨changeCoeff L u v,changeCoeff_mem u hv,(changeCoeff_boundary u hu v).symm⟩

lemma diag_boundary (x : L) {w : Chains A L V} (h : w ∈ cycles A L V i) :
    diag x w ∈ boundaries A L V i := by
  refine ⟨front x w,front_mem x h.1,?_⟩
  rw [cartan,LinearMap.mem_ker.mp h.2,map_zero,sub_zero]

end HaefligerThurston.Pinned.CE
