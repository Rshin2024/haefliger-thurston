import HigherRealTensorLevels

/-!
# The weighted comparison from single-slot polynomial actions

The inputs are the semidirect chart, its cutoff maps, a single scalar
Weyl system, and the coordinate description of supported fields.
All tensor coefficient systems, horizontal contractions, scale bounds
and the corrected total homotopies are constructed.
-/

noncomputable section
namespace HaefligerThurston.WeightedCE
open Module ExteriorAlgebra Pinned Pinned.External Pinned.Pack Pinned.Universal Words Grading

variable {M : Type} [LieRing M] [LieAlgebra ℚ M] {I O J : Submodule ℚ M}
    {L : ℤ → Type} [∀ b, LieRing (L b)] [∀ b, LieAlgebra ℚ (L b)]
    {P B : ∀ b, Submodule ℚ (L b)} {R : Type} [Fintype R] [DecidableEq R]
    {G : Grading M} {Q : ∀ b, Preliminary I O J (B b)} {D : ChartLetters (P:=P) G Q R}

/-- There is no row indexed by p in this input. The mixed commutator
is the one-field action in FieldBridge. -/
structure Calculus (D : ChartLetters (P:=P) G Q R) (A : Type)
    [AddCommGroup A] [Module ℚ A] where
  system : ℤ → Single R A
  filt : Filtration A
  cost : filt.Control system
  fields : ∀ b, FieldBridge (D.polynomial b) (B b) (system b)
  components : ∀ b, 1 ≤ b → ∀ r, ∀ x ∈ Words.fields G Q b r, ∀ a,
    (fields b).get x a ∈ filt.level b r
  synthesis : ∀ b, 1 ≤ b → ∀ r, ∀ a : R, ∀ x ∈ filt.level b r,
    (fields b).put (Pi.single a x) ∈ Words.fields G Q b r

namespace Calculus
variable {A : Type} [AddCommGroup A] [Module ℚ A] (C : Calculus D A)
    (q : ℕ) (b r w : ℤ)


lemma enter (hb : 1 ≤ b) (hw : 0 ≤ w) (v : E (L b))
    (hv : v ∈ markedIn (Words.fields G Q b (r+w)) (Words.fields G Q b r) q)
    (κ : Direction R (Fin q)) :
    (copies (C.system b) (Fin q)).unpack ((C.fields b).upper q v) κ ∈
      C.filt.tensors (Fin q) b r w := by
  have hl : Words.fields G Q b (r+w) ≤ Words.fields G Q b r :=
    fun _ h => ⟨h.1,lower_mono (by omega : r ≤ r+w) h.2⟩
  let f : E (L b) →ₗ[ℚ] External.Tensor (Slots q) A :=
    (LinearMap.proj κ).comp ((copies (C.system b) (Fin q)).unpack.toLinearMap.comp
      ((C.fields b).upper q))
  suffices h : Submodule.span ℚ {v | ∃ x : Fin (q+1) → L b,
      (∀ j, x j ∈ Words.fields G Q b r) ∧ (∃ j, x j ∈ Words.fields G Q b (r+w)) ∧
      ιMulti ℚ (q+1) x = v} ≤ (C.filt.tensors (Fin q) b r w).comap f from
    h (marked_span hl hv)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,⟨j,hj⟩,rfl⟩
  let proj := (LinearMap.proj κ).comp (copies (C.system b) (Fin q)).unpack.toLinearMap
  change proj ((C.fields b).upper q (ιMulti ℚ (q+1) x)) ∈ C.filt.tensors (Fin q) b r w
  rw [FieldBridge.upper_wedge,map_smul,map_sum]
  apply Submodule.smul_mem
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [map_zsmul,←Int.cast_smul_eq_zsmul ℚ]
  apply Submodule.smul_mem
  simp only [proj,LinearMap.comp_apply,LinearMap.proj_apply,LinearEquiv.coe_coe]
  rw [ordered_apply,tuple_apply]
  refine Submodule.subset_span ⟨_,?_,⟨finSuccEquiv q (σ.symm j),?_⟩,rfl⟩
  · intro c
    exact C.components b hb r _ (hx _) _
  · simp only [args,Function.comp_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    exact C.components b hb _ _ hj _

lemma exit (hb : 1 ≤ b) (v : Fiber (C.system b) q)
    (hv : ∀ κ, (copies (C.system b) (Fin q)).unpack v κ ∈ C.filt.tensors (Fin q) b r w) :
    lower (C.system b) q (C.fields b).put v ∈
      markedIn (Words.fields G Q b (r+w)) (Words.fields G Q b r) q := by
  rw [lower_apply]
  refine Submodule.sum_mem _ fun κ _ => ?_
  have h := hv κ
  generalize (copies (C.system b) (Fin q)).unpack v κ = y at h ⊢
  induction h using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨f,hf,⟨c,hc⟩,rfl⟩ := hu
    rw [lower_one]
    refine marked_wedge (fun j => C.synthesis b hb _ _ _ (hf _))
      ⟨(finSuccEquiv q).symm c,?_⟩
    simp only [Equiv.apply_symm_apply]
    exact C.synthesis b hb _ _ _ hc
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul];exact Submodule.smul_mem _ _ h

def row : PolynomialRow D q where
  Y := External.Tensor (Slots q) A
  levels := C.filt.levels (Fin q)
  ops b := copies (C.system b) (Fin q)
  cells b := (C.fields b).row q
  controlled := C.filt.controlled C.cost
  enter b hb r w hw := C.enter q b r w hb hw
  exit b hb r w _ := C.exit q b r w hb

include C in
theorem rough (S : ∀ b, Semidirect (P b) (B b)) : Rough G I O J (Fintype.card R) :=
  PolynomialRow.rough S C.row

end Calculus

structure ScalarChart (G : Grading M) (I O J : Submodule ℚ M) (R : Type)
    [Fintype R] [DecidableEq R] where
  L : ℤ → Type
  [ring : ∀ b, LieRing (L b)]
  [alg : ∀ b, LieAlgebra ℚ (L b)]
  P : ∀ b, Submodule ℚ (L b)
  B : ∀ b, Submodule ℚ (L b)
  S : ∀ b, Semidirect (P b) (B b)
  cutoff : ∀ b, Preliminary I O J (B b)
  letters : ChartLetters (P:=P) G cutoff R
  A : Type
  [add : AddCommGroup A]
  [mod : Module ℚ A]
  calculus : Calculus letters A

end HaefligerThurston.WeightedCE

noncomputable section
namespace HaefligerThurston.WeightedCE
open Grading

variable {M R T : Type} [LieRing M] [LieAlgebra ℚ M] [Fintype R] [DecidableEq R]
    [LinearOrder T] [DenselyOrdered T] {G : Grading M} {F : T → Submodule ℚ M}

attribute [local instance] ScalarChart.ring ScalarChart.alg ScalarChart.add ScalarChart.mod

theorem scalar_contraction (input : ∀ s t, s < t → ∃ stop, s < stop ∧ ∃ O,
      Corridor G F stop t O ∧ Nonempty (ScalarChart G (F s) O (F t) R)) :
    ∀ s t, s < t → UniformLocal G (F s) (F t) (Fintype.card R) := by
  refine weighted_support_induction ?_
  intro s t h
  obtain ⟨stop,hs,O,H,⟨D⟩⟩ := input s t h
  exact ⟨stop,hs,O,H,D.calculus.rough D.S⟩

theorem scalar_comparison (input : ∀ s t, s < t → ∃ stop, s < stop ∧ ∃ O,
      Corridor G F stop t O ∧ Nonempty (ScalarChart G (F s) O (F t) R))
    (support : ∀ a, Respects G (F a)) (s t : T) (hst : s<t) :
    ∃ K : ℤ, 1 ≤ K ∧ ∀ b : ℤ, 1 ≤ b → ∀ a N U : ℤ, (K+1)*b ≤ a →
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card R → ((k : ℤ)*(U-1)<N ∨ U+K*b ≤ N) →
      ∀ z ∈ G.interval (F s) a N k, G.bd N z = 0 →
        ∃ y ∈ G.interval (F t) b U (k+1), G.bd U y = G.cut U z :=
  (scalar_contraction input s t hst).comparison (support s) (support t)

end HaefligerThurston.WeightedCE
