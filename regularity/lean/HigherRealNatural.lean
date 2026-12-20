import HigherRealCEMaps

/-!
# Natural operators on free coefficient rows

A frame is a finite list of coefficient directions. In the universal
row the entry in each direction is itself a differential operator. In
a target row it is an input function. Evaluation of the former on the
latter is required to commute with the Lie action. No flatness of a
specialization is used.
-/

noncomputable section
namespace HaefligerThurston.Pinned.Natural
open Module ExteriorAlgebra CE
open scoped TensorProduct

variable {L I H U Y V : Type} [Fintype I] [DecidableEq I]
    [LieRing L] [LieAlgebra ℚ L]
    [AddCommGroup H] [Module ℚ H] [AddCommGroup U] [Module ℚ U]
    [AddCommGroup Y] [Module ℚ Y] [AddCommGroup V] [Module ℚ V]

structure Source (I H U : Type) [Fintype I] [DecidableEq I]
    [AddCommGroup H] [Module ℚ H] [AddCommGroup U] [Module ℚ U] where
  gen : I → U
  read : I → U →ₗ[ℚ] H
  eval : H →ₗ[ℚ] End ℚ U
  seed : ∀ u, ∑ i, eval (read i u) (gen i) = u
  unit : ∀ i j, eval (read i (gen j)) = if i=j then 1 else 0
  assoc : ∀ i h u, eval (read i (eval h u)) = (eval h).comp (eval (read i u))

structure Target (S : Source I H U) (Y V : Type)
    [AddCommGroup Y] [Module ℚ Y] [AddCommGroup V] [Module ℚ V] where
  read : I → V →ₗ[ℚ] Y
  eval : Y →ₗ[ℚ] U →ₗ[ℚ] V
  seed : ∀ v, ∑ i, eval (read i v) (S.gen i) = v
  assoc : ∀ i y u, eval (read i (eval y u)) = (eval y).comp (S.eval (S.read i u))

variable {S : Source I H U}

def Source.self (S : Source I H U) : Target S H U :=
  ⟨S.read,S.eval,S.seed,S.assoc⟩

abbrev Program (L I U : Type) [LieRing L] [LieAlgebra ℚ L] [AddCommGroup U] [Module ℚ U] :=
  I → E ℚ L →ₗ[ℚ] Chains ℚ L U

def Raises (F : Program L I U) : Prop :=
  ∀ i j (f : Fin i → L), F j (ιMulti ℚ i f) ∈ grade ℚ L U (i+1)

def transfer (L : Type) [LieRing L] [LieAlgebra ℚ L] (g : U →ₗ[ℚ] V) :
    Chains ℚ L U →ₗ[ℚ] Chains ℚ L V := g.lTensor (E ℚ L)

variable (T : Target S Y V) (F : Program L I U)

def run : End ℚ (Chains ℚ L V) :=
  TensorProduct.lift (LinearMap.mk₂ ℚ
    (fun a v => ∑ j, transfer L (T.eval (T.read j v)) (F j a))
    (fun _ _ _ => by simp only [map_add,Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [map_smul,Finset.smul_sum])
    (fun _ _ _ => by simp only [map_add,transfer,LinearMap.lTensor_add,
      LinearMap.add_apply,Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [map_smul,transfer,LinearMap.lTensor_smul,
      LinearMap.smul_apply,Finset.smul_sum]))

lemma run_pair (a : E ℚ L) (v : V) :
    run T F (a ⊗ₜ[ℚ] v) = ∑ j, transfer L (T.eval (T.read j v)) (F j a) := by
  rw [run,TensorProduct.lift.tmul];rfl

lemma run_gen (a : E ℚ L) (j : I) :
    run S.self F (a ⊗ₜ[ℚ] S.gen j) = F j a := by
  rw [run_pair,Finset.sum_eq_single j]
  · change transfer L (S.eval (S.read j (S.gen j))) _ = _
    rw [S.unit,ite_eq_left rfl]
    exact LinearMap.congr_fun (LinearMap.lTensor_id _ _) _
  · intro l _ h
    change transfer L (S.eval (S.read l (S.gen j))) _ = _
    rw [S.unit,ite_eq_right h,transfer,LinearMap.lTensor_zero,LinearMap.zero_apply]
  · simp

lemma run_transfer (y : Y) (w : Chains ℚ L U) :
    run T F (transfer L (T.eval y) w) = transfer L (T.eval y) (run S.self F w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | tmul a u =>
    rw [transfer,LinearMap.lTensor_tmul,run_pair,run_pair,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [T.assoc,transfer,LinearMap.lTensor_comp,LinearMap.comp_apply]
    rfl

lemma transfer_grade (g : U →ₗ[ℚ] V) {w : Chains ℚ L U} {i : ℕ} (h : w ∈ grade ℚ L U i) :
    transfer L g w ∈ grade ℚ L V i := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨f,v,rfl⟩ := h;exact pure_mem f (g v)
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul r _ _ h => rw [map_smul];exact Submodule.smul_mem _ r h

lemma run_grade (hr : Raises F) {w : Chains ℚ L V} {i : ℕ} (h : w ∈ grade ℚ L V i) :
    run T F w ∈ grade ℚ L V (i+1) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f,v,rfl⟩ := h
    rw [CE.pure,run_pair]
    exact Submodule.sum_mem _ fun j _ => transfer_grade _ (hr i j f)
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul r _ _ h => rw [map_smul];exact Submodule.smul_mem _ r h

variable [LieRingModule L U] [LieModule ℚ L U] [LieRingModule L V] [LieModule ℚ L V]

def Compatible (L : Type) [LieRing L] [LieRingModule L U] [LieRingModule L V]
    (T : Target S Y V) : Prop := ∀ y x (u : U), T.eval y ⁅x,u⁆ = ⁅(x:L),T.eval y u⁆

lemma transfer_boundary (h : Compatible L T) (y : Y) (w : Chains ℚ L U) :
    transfer L (T.eval y) (boundary w) = boundary (transfer L (T.eval y) w) := by
  have he := change_boundary (LinearMap.id : L →ₗ[ℚ] L) (T.eval y) (fun _ _ => rfl)
    (h y) w
  have e : change (LinearMap.id : L →ₗ[ℚ] L) (T.eval y) = transfer L (T.eval y) := by
    apply on_words
    intro i x v
    rw [change_pure]
    rfl
  rwa [e] at he

def Contracts (P : End ℚ (Chains ℚ L V)) (i : ℕ) : Prop :=
  ∀ w ∈ grade ℚ L V i, boundary (P w) + P (boundary w) = w

lemma on_seeds (h : Compatible L T) {i : ℕ}
    (hs : ∀ f : Fin i → L, ∀ j, let x := pure ℚ f (S.gen j)
      boundary (run S.self F x) + run S.self F (boundary x) = x) :
    Contracts (run T F) i := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨f,v,rfl⟩ := h'
    have hv : pure ℚ f v = ∑ j, transfer L (T.eval (T.read j v)) (pure ℚ f (S.gen j)) := by
      simp only [CE.pure,transfer,LinearMap.lTensor_tmul,←TensorProduct.tmul_sum,T.seed]
    rw [hv,map_sum,map_sum,map_sum,map_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [run_transfer,←transfer_boundary T h,←transfer_boundary T h,run_transfer,
      ←map_add,hs f j]
  | zero => simp
  | add _ _ _ _ l m => simp only [map_add];rw [add_add_add_comm,l,m]
  | smul r _ _ l => simp only [map_smul,←smul_add,l]

end HaefligerThurston.Pinned.Natural
