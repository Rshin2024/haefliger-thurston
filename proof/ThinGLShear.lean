import ThinGLCore

/-!
# Controlled shear reduction

Adding an arbitrary controlled linear combination of other rows to a
specified row is a product of two positive rank-one transformations.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Rows
open Rapid Set

variable {I J : Type} [Fintype J] [DecidableEq J] {a : Weight I}
  {f g u : I → Operator J} {L : I → Form J} {j : J}

lemma shear (j : J) (hl : Moderate a.val (fun i => ‖L i‖))
    (he : ∀ i, L i (unit j) = 0) : Generated a (fun i => addRow j (L i)) := by
  let K : I → Form J := fun i => coord j + (2:ℝ) • L i
  have hk : Moderate a.val (fun i => ‖K i‖) := by
    apply moderate_smaller (moderate_add (Moderate.const a.val (norm_nonneg (coord j)))
      ((Moderate.const a.val (by norm_num : (0:ℝ) ≤ 2)).mul hl) (fun i => (a.positive i).le))
      (fun _ => norm_nonneg _)
    intro i
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact le_rfl
  have hs (i) : K i (unit j) = 1 := by
    change unit j j + 2 * L i (unit j) = 1
    rw [same,he,mul_zero,add_zero]
  have H := Generated.step j K _ hk hs (constant_positive a (by norm_num : (0:ℝ) < 2))
  have G := Generated.step j (fun _ => coord j) _ (Moderate.const _ (norm_nonneg _))
    (fun _ => same _) (constant_positive a (by norm_num : (0:ℝ) < 1/2))
  have e : (fun i => (rankOne j (coord j) (1/2)).comp (rankOne j (K i) 2)) =
      fun i => addRow j (L i) := by
    funext i
    apply ext_column
    intro k
    rw [LinearMap.comp_apply,rankOne_apply,rankOne_apply,addRow_apply,map_add,map_smul,
      show coord j (unit j) = 1 from same j,smul_eq_mul,mul_one,add_assoc,← add_smul]
    change unit k + ((2-1)*(coord j (unit k) + 2 * L i (unit k)) +
      (1/2-1)*(coord j (unit k) + (2-1)*(coord j (unit k) + 2 * L i (unit k)))) • unit j = _
    ring_nf
  rw [← e]
  exact G.mul H

lemma shear_inverse {L : Form J} (he : L (unit j) = 0) (x : Vec J) :
    addRow j (-L) (addRow j L x) = x := by
  rw [addRow_apply,addRow_apply,neg_apply,map_add,map_smul,he,
    smul_zero,add_zero,add_assoc,← add_smul,add_neg_cancel,zero_smul,add_zero]

def ReducedTo (a : Weight I) (f g : I → Operator J) := Generated a g → Generated a f

lemma ReducedTo.trans (h : ReducedTo a f g) (k : ReducedTo a g u) : ReducedTo a f u :=
  fun z => h (k z)

lemma shear_reduce (j : J) (hl : Moderate a.val (fun i => ‖L i‖))
    (he : ∀ i, L i (unit j) = 0) :
    ReducedTo a f (fun i => (addRow j (L i)).comp (f i)) := by
  intro h
  have hs := shear j (L:=fun i => -L i) (by simpa only [norm_neg] using hl)
    (fun i => by rw [neg_apply,he,neg_zero])
  have e : (fun i => (addRow j (-L i)).comp ((addRow j (L i)).comp (f i))) = f := by
    funext i
    apply ext_column
    intro k
    exact shear_inverse (he i) _
  rw [← e]
  exact hs.mul h

lemma shear_norm (j : J) (L : Form J) (x : Vec J) :
    ‖addRow j L x‖ ≤ (‖L‖+1)*‖x‖ := by
  rw [addRow_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_unit,mul_one,add_mul,one_mul,add_comm ‖x‖]
  exact add_le_add (L.le_opNorm x) le_rfl

structure Controlled (a : Weight I) (f : I → Operator J) : Prop where
  orientation : ∀ i, 0 < LinearMap.det (f i)
  upper : ∃ c : I → ℝ, Moderate a.val c ∧ ∀ i x, ‖f i x‖ ≤ c i * ‖x‖
  lower : ∃ d : I → ℝ, Moderate a.val d ∧ ∀ i x, ‖x‖ ≤ d i * ‖f i x‖

lemma Controlled.shear (h : Controlled a f) (j : J)
    (hl : Moderate a.val (fun i => ‖L i‖)) (he : ∀ i, L i (unit j) = 0) :
    Controlled a (fun i => (addRow j (L i)).comp (f i)) := by
  have hm := hl.add_one (fun i => (a.positive i).le)
  obtain ⟨c,hc,hf⟩ := h.upper
  obtain ⟨d,hd,hg⟩ := h.lower
  refine ⟨?_,⟨_,hm.mul hc,?_⟩,⟨_,hd.mul hm,?_⟩⟩
  · intro i
    rw [LinearMap.det_comp,addRow,LinearMap.transvection.det,
      show (L i).toLinearMap (unit j) = 0 from he i,add_zero,one_mul]
    exact h.orientation i
  · intro i x
    rw [LinearMap.comp_apply,Pi.mul_apply,mul_assoc]
    exact (shear_norm j (L i) _).trans (mul_le_mul_of_nonneg_left (hf i x) (hm.1 i))
  · intro i x
    rw [LinearMap.comp_apply,Pi.mul_apply,mul_assoc]
    apply (hg i x).trans
    apply mul_le_mul_of_nonneg_left _ (hd.1 i)
    have e := shear_norm j (-L i) (addRow j (L i) (f i x))
    rwa [shear_inverse (he i),norm_neg] at e

end HaefligerThurston.ThinArray.Internal.Rows
