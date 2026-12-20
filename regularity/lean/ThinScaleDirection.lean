import ThinScaleZoom
import ThinInternalJoint

/-!
# Extending a scalar frame along a prescribed narrow direction

The track direction is a fixed unit vector. The transverse functional
may vary by slot and has only a moderate norm bound. This includes
nondiagonal rank-one transformations in the all-thin case.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Real Set Filter
open scoped ContDiff

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a b : Weight I} {A : I → ℝ} {u : I → ℝ → ℝ} {F : I → Spatial ℝ}

structure Direction (a : Weight I) (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  vector : D
  unit : ‖vector‖ = 1
  level : I → D →L[ℝ] ℝ
  split : ∀ i, level i vector = 1
  bound : Moderate a.val (fun i => ‖level i‖)

namespace Direction

variable (V : Direction a D)

def along (V : Direction a D) (e : ∀ᶠ i in cofinite, a.val i ≤ b.val i) : Direction b D :=
  ⟨V.vector,V.unit,V.level,V.split,moderate_raise V.bound (fun i => (b.positive i).le) e⟩

def moveAt (i : I) (u : ℝ → ℝ) (z : D × P) : D × P :=
  z + (u (V.level i z.1) - V.level i z.1) • (V.vector,0)

lemma move_first (i : I) (u : ℝ → ℝ) (z : D × P) :
    (V.moveAt i u z).1 = z.1 + (u (V.level i z.1) - V.level i z.1) • V.vector := rfl

lemma move_second (i : I) (u : ℝ → ℝ) (z : D × P) :
    (V.moveAt i u z).2 = z.2 := by simp [moveAt]

lemma move_level (i : I) (u : ℝ → ℝ) (z : D × P) :
    V.level i (V.moveAt i u z).1 = u (V.level i z.1) := by
  rw [move_first,map_add,map_smul,V.split,smul_eq_mul,mul_one,add_sub_cancel]

lemma move_inverse (i : I) (u v : ℝ → ℝ) (he : Function.LeftInverse u v) :
    Function.LeftInverse (V.moveAt (P:=P) i u) (V.moveAt i v) := by
  intro z
  rw [moveAt,V.move_level,he _,moveAt,add_assoc,← add_smul,sub_add_sub_cancel,sub_self,
    zero_smul,add_zero]

lemma move_smooth (i : I) (f : ℝ → ℝ) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (V.moveAt (P:=P) i f) := by
  have g : ContDiff ℝ ∞ (fun z : D × P => V.level i z.1) :=
    (V.level i).contDiff.comp contDiff_fst
  exact contDiff_id.add (((h.comp g).sub g).smul contDiff_const)

def chart (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : I → Spatial ℝ) (i : I) : Spatial (D × P) where
  perm := {
    toFun := V.moveAt i (F i).perm
    invFun := V.moveAt i (F i).perm.symm
    left_inv := V.move_inverse _ _ _ (F i).perm.left_inv
    right_inv := V.move_inverse _ _ _ (F i).perm.right_inv }
  smooth := V.move_smooth _ _ (F i).smooth
  inverse := V.move_smooth _ _ (F i).inverse

lemma chart_apply (F : I → Spatial ℝ) (i : I) (z : D × P) :
    (V.chart P F i).perm z = V.moveAt i (F i).perm z := rfl

lemma jets (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ha : ∀ i, 0 ≤ A i) (he : ∀ᶠ i in cofinite, a.val i ≤ A i)
    (h : Jets A (fun _ => univ) u) : Jets A (fun _ => univ) (fun i => V.moveAt (P:=P) i (u i)) := by
  let U := fun _ : I => (univ : Set (D × P))
  have hj := (Jets.linear A U (ContinuousLinearMap.fst ℝ D P)).post V.level
    (moderate_raise V.bound ha he)
  have hn := hj.scale (r:=fun _ => -1) (by
    simpa only [abs_neg,abs_one] using (Moderate.const A zero_le_one))
  have hc := (h.comp hj ha (fun _ _ _ => mem_univ _)).add hn ha
  let L : ℝ →L[ℝ] D × P := (ContinuousLinearMap.id ℝ ℝ).smulRight (V.vector,0)
  have hg := (Jets.identity A U).add (hc.post (fun _ => L) (Moderate.const _ (norm_nonneg _))) ha
  have e : (fun i => V.moveAt (P:=P) i (u i)) =
      fun i => id + (L ∘ ((u i ∘ (V.level i ∘ ContinuousLinearMap.fst ℝ D P)) +
        fun z => (-1:ℝ) • V.level i z.1)) := by
    funext i z
    simp [moveAt,L,sub_eq_add_neg,add_smul]
  rw [e]
  exact hg

lemma cost (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ha : ∀ i, 0 ≤ A i) (he : ∀ᶠ i in cofinite, a.val i ≤ A i)
    (h : Line.Regular A F) : Cost A (V.chart P F) :=
  cost_from_jets (fun _ _ => (V.jets P ha he h.direct).restrict (fun _ => subset_univ _))
    (fun _ _ => (V.jets P ha he h.inverse).restrict (fun _ => subset_univ _))

end Direction
end HaefligerThurston.ThinArray.Internal
