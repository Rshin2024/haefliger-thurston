import ThinArrayCore
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Smooth parameter estimates in product coordinates

A joint compact diffeomorphism fixing its parameter induces a family
of ordinary diffeomorphisms. Restricting it to a slice does not increase
the fixed-order displacement bounds. The slice can vary with the slot.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid
open scoped ContDiff

variable {I E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {w : I → ℝ}

def Covers (g : Diff (P × E)) (p : P → Diff E) := ∀ t : P, ∀ x : E, g • (t,x) = (t,p t • x)

variable {g : Diff (P × E)} {p : P → Diff E}

lemma Covers.inv (h : Covers g p) : Covers g⁻¹ (fun t => (p t)⁻¹) := by
  intro t x
  apply MulAction.injective g
  dsimp only
  rw [smul_inv_smul,h,smul_inv_smul]

lemma Covers.smooth (h : Covers g p) :
    ContDiff ℝ ∞ (fun z : P × E => p z.1 • z.2) := by
  have e : (fun z : P × E => p z.1 • z.2) = Prod.snd ∘ act g := by
    funext z
    change p z.1 • z.2 = (g • (z.1,z.2)).2
    rw [h]
  rw [e]
  exact (Rapid.smooth g).snd

lemma slice_size {u : P × E → P × E} (hu : ContDiff ℝ ∞ u) {n : ℕ} {C : ℝ}
    (h : Size u n C) (t : P) : Size (fun x => (u (t,x)).2) n C := by
  let L := ContinuousLinearMap.inr ℝ P E
  let M := ContinuousLinearMap.snd ℝ P E
  let v := fun z => u ((t,(0:E))+z)
  have hv : ContDiff ℝ ∞ v := hu.comp (contDiff_const.add contDiff_id)
  have hl : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖((0:P),x)‖ ≤ 1*‖x‖
    simp
  have hm : ‖M‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  have he : (fun x => (u (t,x)).2) = M ∘ (v ∘ L) := by
    funext x
    change (u (t,x)).2 = (u ((t,(0:E))+((0:P),x))).2
    simp
  rw [he]
  intro x k hk
  apply (M.norm_iteratedFDeriv_comp_left ((hv.comp L.contDiff).contDiffAt) (by simp)).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) hm).trans
  rw [L.iteratedFDeriv_comp_right hv x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _)
    (show ∏ _ : Fin k, ‖L‖ ≤ 1 by simpa using
      (show ‖L‖^k ≤ 1 from pow_le_one₀ (norm_nonneg L) hl))).trans
  unfold v
  rw [iteratedFDeriv_comp_add_left]
  exact h _ k hk

lemma Covers.size (h : Covers g p) {n : ℕ} {C : ℝ} (e : Size (move g) n C) (t : P) :
    Size (move (p t)) n C := by
  have he : move (p t) = fun x => (move g (t,x)).2 := by
    funext x
    rw [move_apply,move_apply,h]
    rfl
  rw [he]
  exact slice_size (smooth_move g) e t

variable {G : I → Diff (P × E)} {f : I → P → Diff E}

lemma slice_decay (h : ∀ i, Covers (G i) (f i)) (e : Decays w G) (t : I → P) :
    Decays w (fun i => f i (t i)) := by
  intro n
  obtain ⟨C,hC,he⟩ := e n
  exact ⟨_,hC,fun i => (h i).size (he i) (t i)⟩

def Joint (w : I → ℝ) (f : I → P → Diff E) :=
  ∃ G : I → Diff (P × E), Both w G ∧ ∀ i, Covers (G i) (f i)

lemma Joint.inv (h : Joint w f) : Joint w (fun i t => (f i t)⁻¹) := by
  obtain ⟨G,hG,he⟩ := h
  exact ⟨G⁻¹,hG.inv,fun i => (he i).inv⟩

lemma Joint.slice (h : Joint w f) (t : I → P) : Both w (fun i => f i (t i)) := by
  obtain ⟨G,hG,he⟩ := h
  exact ⟨slice_decay he hG.1 t,slice_decay (f:=fun i t => (f i t)⁻¹)
    (fun i => (he i).inv) hG.2 t⟩

end HaefligerThurston.ThinArray
