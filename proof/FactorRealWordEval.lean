import FactorRealEntries

/-!
# Continuity and support of the actual finite low word
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff NNReal commutatorElement

section Families

variable {I X : Type} [Fintype I] [TopologicalSpace X] {S : Set X}
  {A B : X → Disk (Space I)}

structure Family (S : Set X) (A : X → Disk (Space I)) : Prop where
  eval : ∀ z : Space I, ContinuousOn (fun x => A x • z) S
  bounds : ∃ M : ℝ, ∀ x ∈ S, Lip (⇑(asHomeo (A x))) M ∧ Lip (⇑(asHomeo (A x)).symm) M

lemma Family.small (h : ∀ x ∈ S, SmallMap (asHomeo (A x)) (displacement (A x)))
    (he : ∀ z : Space I, ContinuousOn (fun x => A x • z) S) : Family S A := by
  refine ⟨he,2,fun x hx => ⟨?_,(h x hx).inverse_lip⟩⟩
  have hs := h x hx
  have hL := lipschitzWith_of_nnnorm_fderiv_le (C := ⟨2,by norm_num⟩)
    (hs.forward.differentiable (by simp)) (fun y => (NNReal.coe_le_coe).mp (hs.speeds y).1)
  exact ⟨by norm_num,hL.dist_le_mul⟩

lemma Family.inverse (ha : Family S A) : Family S (fun x => (A x)⁻¹) := by
  obtain ⟨M,hM⟩ := ha.bounds
  exact ⟨inverse_eval (T:=fun x => asHomeo (A x)) (fun x hx => (hM x hx).2) ha.eval,
    M,fun x hx => ⟨(hM x hx).2,(hM x hx).1⟩⟩

lemma Family.mul (ha : Family S A) (hb : Family S B) : Family S (fun x => A x * B x) := by
  obtain ⟨M,hM⟩ := ha.bounds
  obtain ⟨D,hD⟩ := hb.bounds
  refine ⟨?_,M*D,fun x hx => ?_⟩
  · intro z
    exact moving_eval (T:=fun x => ⇑(asHomeo (A x))) (fun x hx => (hM x hx).1)
      ha.eval (hb.eval z)
  · exact ⟨(hM x hx).1.comp (hD x hx).1,
      ((hD x hx).2.comp (hM x hx).2).mono (mul_comm D M).le⟩

lemma Family.comm (ha : Family S A) (hb : Family S B) :
    Family S (fun x => ⁅A x,B x⁆) :=
  ((ha.mul hb).mul ha.inverse).mul hb.inverse

lemma family_word {κ : Type} (a b : κ → X → Disk (Space I))
    (ha : ∀ i, Family S (a i)) (hb : ∀ i, Family S (b i)) (l : List κ) :
    Family S (fun x => word (l.map (fun i => (a i x,b i x)))) := by
  induction l with
  | nil =>
    exact ⟨fun _ => continuousOn_const,1,fun _ _ =>
      ⟨⟨zero_le_one,fun _ _ => (one_mul _).symm.le⟩,
        ⟨zero_le_one,fun _ _ => (one_mul _).symm.le⟩⟩⟩
  | cons i l ih => exact ((ha i).comm (hb i)).mul ih

lemma word_fixed (l : List (Disk (Space I) × Disk (Space I))) (x : Space I)
    (h : ∀ z ∈ l, ⁅z.1,z.2⁆ • x = x) : word l • x = x := by
  induction l with
  | nil => exact one_smul _ _
  | cons z l ih =>
    rcases z with ⟨A,B⟩
    rw [word,mul_smul,ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    exact h _ (List.mem_cons_self ..)

end Families

namespace Plan.Small
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {μ : Measure (Space I)} [μ.IsAddHaarMeasure]
  {s m : ℕ} {F : Frame I m} {δ : ℝ} {h : Jet I}
  {z : Plan μ F s} (H : z.Small δ) (p : Smoothing μ (freq δ) z.C)

include H

lemma raw_family : Family (onBall μ s (δ^16)) (fun v => word (F.list δ (p.p v))) := by
  let a := fun i (_ : Jet I) => F.left δ i
  let b := fun i (v : Jet I) => F.right δ (p.p v) i
  have ha (i : Fin m) : Family (onBall μ s (δ^16)) (a i) :=
    Family.small (fun _ _ => H.left_small i) (fun x => continuousOn_const (c:=F.left δ i • x))
  have hb (i : Fin m) : Family (onBall μ s (δ^16)) (b i) := by
    apply Family.small (fun _ hv => H.right_small p hv i)
    intro x
    have he : Continuous (fun v : Jet I =>
        x + (time δ)⁻¹ • (F.coeff i x • p.p v x)) :=
      by have := p.continuous x; fun_prop
    apply he.continuousOn.congr
    intro v hv
    change F.right δ (p.p v) i • x = _
    rw [smul_eq,H.right_eq p hv]
    rfl
  have he := family_word a b ha hb (List.ofFn (id : Fin m → Fin m))
  simp only [List.map_ofFn] at he
  exact he

lemma raw_support (hh : h ∈ onBall μ s (δ^16)) (x : Space I) (hx : 1+δ/8 < ‖x‖) :
    word (F.list δ (p.p h)) • x = x := by
  apply word_fixed
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  have hs (y : Space I) (hy : 1+δ^2 < ‖y‖) : F.second i (p.p h) y = 0 := by
    apply F.second_zero
    apply p.support
    rw [Range.radius]
    exact hy
  exact (H.pair p hh i).comm_support hs x (H.outer.trans_lt hx)

end Plan.Small
end HaefligerThurston.Factor.Concrete
