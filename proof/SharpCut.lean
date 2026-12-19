import SharpTransfer

/-!
# Removing the defect of the cutoff
The parameter on polynomial tests is just an arbitrary vector field.
The inner field makes the cutoff errors invisible by the CE identity.
-/

namespace HaefligerThurston.Sharp
open HaefligerThurston.WeightedCE
variable {ι A M : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  [AddCommGroup M] [Module ℚ M] {C : Chart ι A} {S T U V : Submodule ℚ (ι → A)}
  {q : ℕ} {B : ℕ → ℕ → Pairing ι A M}
local notation "⟪" X ", " Y "⟫" => vfBracket C X Y

def InnerLaw (C : Chart ι A) (T : Submodule ℚ (ι → A)) (D : Pairing ι A M) :=
  ∀ P X Y, Y ∈ T →
    D (vfBracket C P X) Y + D X (vfBracket C P Y) = D P (vfBracket C X Y)

def MidLaw (C : Chart ι A) (U : Submodule ℚ (ι → A)) (D : Pairing ι A M) :=
  ∀ P ∈ U, ∀ X ∈ U, ∀ Y ∈ U,
    D (vfBracket C P X) Y + D X (vfBracket C P Y) = D P (vfBracket C X Y)

lemma Laws.mid [Nontrivial ι] (h : Laws C S B q) (c : Collar C U S) {m : ℕ} (hm : 4*q ≤ m) :
    MidLaw C U (B (m-q) q) := by
  intro P hp X hx Y hy
  have e := h.law q q (m-2*q) le_rfl le_rfl (by omega) P X Y (c.sub hx) (c.sub hy)
  rw [h.common c hm (by omega) (by omega) (by omega) (c.inner.mixed _ _ hx) hy,
    h.common c hm le_rfl (by omega) (by omega) hx (c.inner.mixed _ _ hy),
    h.common c hm le_rfl (by omega) (by omega) hp (c.inner.mixed _ _ hy)] at e
  exact e

namespace Collar
variable (c : Collar C V U)

def testPair (D : Pairing ι A M) : Pairing ι A M :=
  LinearMap.mk₂ ℚ (fun X Y => D (c.cut X) (c.cut Y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

@[simp] lemma testPair_apply (D : Pairing ι A M) (X Y : ι → A) :
    c.testPair D X Y = D (c.cut X) (c.cut Y) := rfl

lemma fixed_right (X Y : ι → A) (hy : Y ∈ V) :
    ⟪X,c.cut Y⟫ = ⟪X,Y⟫ := by rw [c.id _ hy]

lemma removed_inner (X Y : ι → A) (hy : Y ∈ V) :
    ⟪c.cut X,c.cut Y⟫ = c.cut ⟪X,Y⟫ := by
  rw [c.id _ hy,c.action _ _ hy,c.id _ (c.inner.mixed _ _ hy)]

lemma bracket_defect (P X Y : ι → A) (hy : Y ∈ V) :
    ⟪⟪c.cut P,c.cut X⟫ - c.cut ⟪P,X⟫,Y⟫ = 0 := by
  have e (g h : ι → A) : ⟪g-h,Y⟫ = ⟪g,Y⟫ - ⟪h,Y⟫ := by
    change bracketMap C (g-h) Y = bracketMap C g Y - bracketMap C h Y
    rw [map_sub,LinearMap.sub_apply]
  rw [e,vf_jacobi,c.action _ _ hy,c.action _ _ hy,
    c.action _ _ (c.inner.mixed X _ hy),c.action _ _ (c.inner.mixed P _ hy),
    c.action _ _ hy,vf_jacobi,sub_self]

theorem cut_defect_pairs {D : Pairing ι A M} (sm : Collar C T V)
    (law : MidLaw C U D) (P X Y : ι → A) (hy : Y ∈ T) :
    D ⟪c.cut P,c.cut X⟫ Y = D (c.cut ⟪P,X⟫) Y := by
  let err := ⟪c.cut P,c.cut X⟫ - c.cut ⟪P,X⟫
  have he : err ∈ U := U.sub_mem (c.outer.mixed _ _ (c.support X)) (c.support _)
  have z : Y ∈ derived C V := sm.generates hy
  have hzero : D err Y = 0 := by
    clear hy
    induction z using Submodule.span_induction with
    | mem Y h' =>
      obtain ⟨a,ha,b,hb,rfl⟩ := h'
      rw [←law _ he _ (c.sub ha) _ (c.sub hb)]
      have ea : ⟪err,a⟫ = 0 := c.bracket_defect P X _ ha
      have eb : ⟪err,b⟫ = 0 := c.bracket_defect P X _ hb
      rw [ea,eb,map_zero,map_zero,LinearMap.zero_apply,zero_add]
    | zero => simp
    | add _ _ _ _ i j => rw [map_add,i,j,zero_add]
    | smul r _ _ i => rw [map_smul,i,smul_zero]
  unfold err at hzero
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at hzero
  exact hzero

theorem inner_law {D : Pairing ι A M} (sm : Collar C T V) (law : MidLaw C U D) :
    InnerLaw C T (c.testPair D) := by
  intro P X Y hy
  have e := law _ (c.support P) _ (c.support X) _ (c.support Y)
  rw [c.removed_inner P Y (sm.sub hy),c.removed_inner X Y (sm.sub hy),
     c.id _ (sm.sub hy),c.cut_defect_pairs sm law _ _ _ hy] at e
  rw [testPair_apply,testPair_apply,testPair_apply,c.id _ (sm.sub hy)]
  exact e

end Collar
end HaefligerThurston.Sharp
