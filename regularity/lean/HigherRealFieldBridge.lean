import HigherRealExteriorSlots

/-! The lift to supported tensor coefficients is the normalized
alternation of the independent coefficient tuple. The projection
is exterior multiplication of the decoded directions. -/

noncomputable section
namespace HaefligerThurston.WeightedCE
open Module ExteriorAlgebra Pinned Pinned.External

variable {L R A : Type} [LieRing L] [LieAlgebra ℚ L] {P B : Submodule ℚ L}
    [Fintype R] [DecidableEq R] [AddCommGroup A] [Module ℚ A]
    {p : ℕ}

lemma W_span : W B p ≤ Submodule.span ℚ {v | ∃ f : Fin p → L,
    (∀ j, f j ∈ B) ∧ ιMulti ℚ p f = v} := by
  intro v hv
  induction hv using W_induction with
  | scalar r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨0,fun j => Fin.elim0 j,ιMulti_zero_apply _⟩)
  | add _ _ _ _ _ h k => exact Submodule.add_mem _ h k
  | cons i x u hx hu h =>
    clear hu
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f,hf,rfl⟩ := h
      refine Submodule.subset_span ⟨Matrix.vecCons x f,?_,?_⟩
      · intro j
        exact Fin.cases (by simpa using hx) (fun j => by simpa using hf j) j
      · rw [ιMulti_succ_apply];simp
    | zero => rw [mul_zero];exact Submodule.zero_mem _
    | add _ _ _ _ h k => rw [mul_add];exact Submodule.add_mem _ h k
    | smul c _ _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h

lemma act_wedge (x : L) (f : Fin p → L) :
    act x (ιMulti ℚ p f) = ∑ j, ιMulti ℚ p (Function.update f j ⁅x,f j⁆) :=
  CE.act_wedge _ _

structure FieldBridge (D : Letters P (Positive R ℚ)) (B : Submodule ℚ L) (W : Single R A) where
  put : (R → A) →ₗ[ℚ] L
  get : L →ₗ[ℚ] R → A
  land : ∀ x, put x ∈ B
  left : ∀ x, get (put x) = x
  right : ∀ x ∈ B, put (get x) = x
  action : ∀ f x, ⁅D.put f,put x⁆ = put (fieldAction W f x)

namespace FieldBridge
variable {D : Letters P (Positive R ℚ)} {S : Single R A} (F : FieldBridge D B S) (q : ℕ)

def insertion : MultilinearMap ℚ (fun _ : Fin (q+1) => L) (Fiber S q) :=
  (ordered S q).compLinearMap fun _ => F.get

def upper : E L →ₗ[ℚ] Fiber S q :=
  ((q+1).factorial : ℚ)⁻¹ • liftAlternating
    (fun n => if h : q+1=n then h ▸ MultilinearMap.alternatization (F.insertion q) else 0)

lemma upper_wedge (x : Fin (q+1) → L) :
    F.upper q (ιMulti ℚ (q+1) x) =
    ((q+1).factorial : ℚ)⁻¹ • ∑ σ : Equiv.Perm (Fin (q+1)),
      (Equiv.Perm.sign σ : ℤ) • ordered S q (fun j => F.get (x (σ j))) := by
  rw [upper,LinearMap.smul_apply,liftAlternating_apply_ιMulti,dite_eq_left rfl,
    MultilinearMap.alternatization_apply]
  congr 1

lemma lower_upper {v : E L} (hv : v ∈ W B (q+1)) :
    lower S q F.put (F.upper q v) = v := by
  have h := W_span hv
  clear hv
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,hx,rfl⟩ := h
    rw [upper_wedge,map_smul,map_sum]
    have he (σ : Equiv.Perm (Fin (q+1))) :
        lower S q F.put ((Equiv.Perm.sign σ : ℤ) •
          ordered S q (fun j => F.get (x (σ j)))) = ιMulti ℚ (q+1) x := by
      rw [map_zsmul,lower_ordered]
      have e : F.put ∘ (fun j => F.get (x (σ j))) = x ∘ σ :=
        funext fun j => F.right _ (hx _)
      rw [e,AlternatingMap.map_perm,←Units.smul_def,smul_smul,Int.units_mul_self,one_smul]
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
      ←Nat.cast_smul_eq_nsmul ℚ]
    exact inv_smul_smul₀ (show ((q+1).factorial : ℚ) ≠ 0 from
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) _
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add,h,k]
  | smul r _ _ h => rw [map_smul,map_smul,h]

lemma lower_land (v : Fiber S q) : lower S q F.put v ∈ W B (q+1) := by
  refine ordered_induction S q (P:=fun t => lower S q F.put t ∈ W B (q+1)) ?_ ?_ ?_ v
  · intro x
    rw [lower_ordered]
    exact wedge_mem fun j => F.land _
  · intro a b h k;rw [map_add];exact Submodule.add_mem _ h k
  · intro r a h;rw [map_smul];exact Submodule.smul_mem _ _ h

lemma lower_act (f : Positive R ℚ) (v : Fiber S q) :
    lower S q F.put ⁅f,v⁆ = act (D.put f) (lower S q F.put v) := by
  refine ordered_induction S q (P:=fun w =>
    lower S q F.put ⁅f,w⁆ = act (D.put f) (lower S q F.put w)) ?_ ?_ ?_ v
  · intro x
    rw [ordered_action,map_sum,lower_ordered,act_wedge]
    exact Finset.sum_congr rfl fun j _ => by
      rw [lower_ordered,Function.comp_update,Function.comp_apply,F.action]
  · intro a b h k;simp only [lie_add,map_add,h,k]
  · intro r a h;rw [lie_smul,map_smul,h,map_smul,map_smul]

lemma input_one (f : Positive R ℚ) {x : L} (hx : x ∈ B) :
    F.get ⁅D.put f,x⁆ = fieldAction S f (F.get x) := by
  conv_lhs => rw [←F.right x hx]
  rw [F.action,F.left]

lemma upper_act (f : Positive R ℚ) {v : E L} (hv : v ∈ W B (q+1)) :
    F.upper q (act (D.put f) v) = ⁅f,F.upper q v⁆ := by
  have h := W_span hv
  clear hv
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,hx,rfl⟩ := h
    let u := CE.action ℚ f (V:=Fiber S q)
    change _ = u (F.upper q (ιMulti ℚ (q+1) x))
    rw [act_wedge,map_sum]
    simp only [upper_wedge,←Finset.smul_sum,map_smul,map_sum,map_zsmul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [←Finset.smul_sum]
    congr 1
    change _ = ⁅f,ordered S q (fun j => F.get (x (σ j)))⁆
    rw [ordered_action]
    symm
    refine Fintype.sum_equiv σ _ _ fun j => ?_
    congr 1
    funext t
    by_cases ht : t=j
    · subst t;simp [F.input_one f (hx _)]
    · simp [ht,σ.injective.ne ht]
  | zero => simp
  | add _ _ _ _ h k => simp only [map_add,h,k,lie_add]
  | smul r _ _ h => rw [map_smul,map_smul,h,map_smul,lie_smul]

def row : Bridge D B (q+1) (Fiber S q) where
  encode := F.upper q
  decode := lower S q F.put
  supported := F.lower_land q
  recover _ := F.lower_upper q
  input f _ := F.upper_act q f
  output := F.lower_act q

end FieldBridge
end HaefligerThurston.WeightedCE
