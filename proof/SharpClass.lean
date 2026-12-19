import SharpFinish
import WeightedCEOptimal

/-! Sharp vanishing in the CE complex with the actual slotwise projection. -/
namespace HaefligerThurston.Sharp
noncomputable section
open HaefligerThurston.WeightedCE HaefligerThurston.WeightedCE.Grading
open ExteriorAlgebra

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {G : Grading L} {D : Grading M}
  {J A : Type} [Fintype J] [DecidableEq J] [CommRing A] [Algebra ℚ A]
  {C : Chart J A} {S T U V : Submodule ℚ (J → A)}
  {a q N R : ℕ} {t : ℤ} {z : E L}

theorem pairing_laws (P : Current D (vfBracket C) S) (q R : ℕ) : Laws C S (P.pairing q R) q := by
  refine ⟨?_,P.restricted q R⟩
  intro a b X Y
  rw [P.pairing_apply,P.pairing_apply, ← map_neg]
  exact congrArg (D.classOf q R) (eq_neg_of_add_eq_zero_left (ι_add_mul_swap ..))

/-- The support collars T ⊂ V ⊂ U ⊂ S sit inside the target. No
positive homology group or contractibility assumption is part of the data. -/
structure Inclusion (F : GradedMap G D) (P : Current D (vfBracket C) S)
    (T V U : Submodule ℚ (J → A)) (a : ℕ) where
  sm : Collar C T V
  mid : Collar C V U
  big : Collar C U S
  covers : ∀ x : Slot G, (a : ℤ) ≤ x.wt → ∃ X ∈ T, F.f x.val = P.T x.wt.toNat X
  faithful : ∀ i X, X ∈ T → P.T i X = 0 → X = 0

namespace Inclusion
variable [Nontrivial J] {F : GradedMap G D} {P : Current D (vfBracket C) S}
    (H : Inclusion F P T V U a)

include H

lemma evaluate (ha : 2*q ≤ a) (hm : 2*(a:ℤ) ≤ t) (R : ℕ) (hz : z ∈ G.part a 2 t) :
    ∃ (f : (J → A) →ₗ[ℚ] Classes D q R) (Y : J → A), Y ∈ T ∧
      d (F.chain z) = ι ℚ (P.T t.toNat Y) ∧ D.classOf q R (F.chain z) = f Y := by
  obtain ⟨f,hf⟩ := sharp_factorization (pairing_laws P q R) H.sm H.mid H.big t.toNat (by omega)
  refine ⟨f,?_⟩
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨xs,h,l,e,rfl⟩ := hz
    obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp l
    simp only [mass_cons,mass_nil,add_zero] at e
    have hx := h x (by simp)
    have hy := h y (by simp)
    obtain ⟨X,hX,ex⟩ := H.covers x hx
    obtain ⟨Y,hY,ey⟩ := H.covers y hy
    refine ⟨vfBracket C X Y,H.sm.inner.mixed X _ hY,?_⟩
    have he : F.chain (word [x,y]) =
        ι ℚ (P.T x.wt.toNat X) * ι ℚ (P.T y.wt.toNat Y) := by
      change ExteriorAlgebra.map F.f (word [x,y]) = _
      rw [pair_word,map_mul,map_apply_ι,map_apply_ι,ex,ey]
    rw [he,d_pair,P.mixed _ _ _ _ (H.big.sub (H.mid.sub (H.sm.sub hY))),
        show x.wt.toNat+y.wt.toNat=t.toNat from by omega]
    exact ⟨rfl, hf _ _ (by omega) (by omega) (by omega) X hX Y hY⟩

  | zero => exact ⟨0,T.zero_mem,by simp⟩
  | add x y _ _ h k =>
    obtain ⟨X,hX,dx,fx⟩ := h
    obtain ⟨Y,hY,dy,fy⟩ := k
    exact ⟨X+Y,T.add_mem hX hY,by simp only [map_add,dx,dy,fx,fy,and_self]⟩
  | smul r x _ h =>
    obtain ⟨X,hX,dx,fx⟩ := h
    exact ⟨r • X,T.smul_mem r hX,by simp only [map_smul,dx,fx,and_self]⟩

lemma high (ha : 2*q ≤ a) (hr : R+q ≤ max N (2*a)) (ht : N ≤ t)
    (hz : z ∈ G.part a 2 t) : D.classOf q R (F.chain z) = 0 := by
  refine part_eq (D.classOf q R ∘ₗ F.chain) 0 hz ?_
  intro xs h l e
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp l
  simp only [mass_cons,mass_nil,add_zero] at e
  have hx := h x (by simp)
  have hy := h y (by simp)
  obtain ⟨X,hX,ex⟩ := H.covers x hx
  obtain ⟨Y,hY,ey⟩ := H.covers y hy
  change D.classOf q R (ExteriorAlgebra.map F.f (word [x,y])) = 0
  rw [pair_word,map_mul,map_apply_ι,map_apply_ι,ex,ey]
  change P.pairing q R x.wt.toNat y.wt.toNat X Y = 0
  rw [(pairing_laws P q R).common H.big (m:=t.toNat) (by omega) (by omega) (by omega)
    (by omega) (H.mid.sub (H.sm.sub hX)) (H.mid.sub (H.sm.sub hY)),P.killed_left q R (by omega)]

end Inclusion
end
end HaefligerThurston.Sharp
