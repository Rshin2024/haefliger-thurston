import FiniteCritical.ExtendBounds
import FiniteCritical.PackInverse
import FiniteCritical.Control

/-!
# The end of the exceptional-set decomposition

The constructed field v agrees with f off the open exceptional set.
The top-derivative estimate on v is used only inside that set. Outside,
it follows from vanishing of the actual jets of f-v there.
-/

noncomputable section
namespace Critical.Extend

open Equiv Set Metric
open Critical.Overlap
open FiniteOrderTools
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Set X} {f v w : X → X} {r : ℕ} {A B C R : ℝ}

theorem sub_size (hf : ContDiff ℝ r f) (hv : ContDiff ℝ r v)
    (hf' : Rapid.Size f r C) (hv' : Rapid.Size v r A) :
    Rapid.Size (f-v) r (C+A) := by
  intro x j hj
  rw [iteratedFDeriv_sub (Calculus.lower hf hj) (Calculus.lower hv hj),Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add (hf' x j hj) (hv' x j hj))

variable [ProperSpace X] [Nontrivial X]

/-- Equations (11) and (12) from the estimates obtained in the open set. -/
theorem split (hE : IsOpen E) (hB : E ⊆ closedBall (0:X) R) (hR : R < 1)
    (hf : ContDiff ℝ r f) (hout : ∀ x, x ∉ closedBall (0:X) R → f x = 0)
    (hf' : Rapid.Size f r C) (hv : ContDiffOn ℝ r v E)
    (he : ∀ x, x ∉ E → v x = f x) (hl : Little E (f-v) r)
    (hin : ∀ x ∈ E, ‖iteratedFDeriv ℝ r v x‖ ≤ A)
    (hoff : ∀ x, x ∉ E → ‖iteratedFDeriv ℝ r f x‖ ≤ A) :
    ContDiff ℝ r v ∧ (∀ x, x ∉ closedBall (0:X) R → v x = 0) ∧
    Rapid.Size v r A ∧ Rapid.Size (f-v) r (C+A) ∧ Flat E (f-v) r (C+A) := by
  have hw : ContDiffOn ℝ r (f-v) E := hf.contDiffOn.sub hv
  have h0 : ∀ x, x ∉ E → (f-v) x = 0 :=
    fun x hx => sub_eq_zero.mpr (he x hx).symm
  obtain ⟨hc,hz⟩ := extend hE hw h0 hl
  have hv' : ContDiff ℝ r v := by
    have h : ContDiff ℝ r (f - (f-v)) := hf.sub hc
    rwa [sub_sub_cancel] at h
  have hvo : ∀ x, x ∉ closedBall (0:X) R → v x = 0 :=
    fun x hx => (he x (fun h => hx (hB h))).trans (hout x hx)
  have ht (x : X) : ‖iteratedFDeriv ℝ r v x‖ ≤ A := by
    by_cases hx : x ∈ E
    · exact hin x hx
    · have h := hz x hx r le_rfl
      rw [iteratedFDeriv_sub hf hv', Pi.sub_apply] at h
      rw [← sub_eq_zero.mp h]
      exact hoff x hx
  have hk := size_of_top hR hv' hvo ht
  have hd := sub_size hf hv' hf' hk
  exact ⟨hv',hvo,hk,hd,flat_of_size hE (nonempty_compl_of_bounded hB) hw h0 hl hd⟩

/-- Realize a small error field with all of its jets controlled, as an actual
compact permutation. The forward displacement is exactly the supplied field. -/
theorem realize (hr : 1 ≤ r) (hc : ContDiff ℝ r w)
    (hout : ∀ x, x ∉ closedBall (0:X) R → w x = 0)
    (hw : Rapid.Size w r B) (hs : 2 * Calculus.cost r * B ≤ 1) :
    ∃ H : Perm X, (H : X → X) - id = w ∧ Small r R B H := by
  have hb : B < 1 := by
    have h := mul_le_mul_of_nonneg_right (Calculus.cost_ge r) (hw 0).nonneg
    linarith
  obtain ⟨H,hH,ha,hi⟩ := Pack.small_perm hr hc hw hb
  refine ⟨H,hH,?_,ha,hi,?_⟩
  · intro x hx
    rw [Pack.perm_eq_add_disp H x,hH,hout x hx,add_zero]
  · change Rapid.Size (Pack.disp H) r _
    rwa [hH]

/-- Equation (13). The second factor has exactly the vanishing jet field.
The cost of the first factor is linear in the good-field size A. -/
theorem factor {D : Perm X} (hr : 1 ≤ r) (hD : Small r R C D)
    (hd : (D : X → X) - id = f)
    (hE : IsOpen E) (hB : E ⊆ closedBall (0:X) R) (hR : R < 1)
    (hv : ContDiffOn ℝ r v E) (he : ∀ x, x ∉ E → v x = f x)
    (hl : Little E (f-v) r)
    (hin : ∀ x ∈ E, ‖iteratedFDeriv ℝ r v x‖ ≤ A)
    (hoff : ∀ x, x ∉ E → ‖iteratedFDeriv ℝ r f x‖ ≤ A)
    (hs : 2 * Calculus.cost r * (C+A) ≤ 1) :
    ∃ G H : Perm X, D = G * H ∧ (H : X → X) - id = f-v ∧
      (G : X → X) - id = v ∘ H.symm ∧
      Small r R (A * (1 + Calculus.cost r)) G ∧ Small r R (C+A) H ∧
      Flat E (f-v) r (C+A) ∧ Rapid.Size v r A := by
  have hf : ContDiff ℝ r f := hd ▸ hD.regular.sub contDiff_id
  have hsize : Rapid.Size f r C := hd ▸ hD.size
  have hout (x : X) (hx : x ∉ closedBall (0:X) R) : f x = 0 := by
    rw [← hd]
    exact sub_eq_zero.mpr (hD.supp x hx)
  obtain ⟨hv',hvo,hvsize,hw,hflat⟩ := split hE hB hR hf hout hsize hv he hl hin hoff
  obtain ⟨H,hH,hsmall⟩ := realize hr hflat.regular
    (fun x hx => sub_eq_zero.mpr ((hout x hx).trans (hvo x hx).symm)) hw hs
  let G := D * H⁻¹
  have hg : (G : X → X) - id = v ∘ H.symm := by
    funext x
    have h1 := congrFun hd (H.symm x)
    have h2 := congrFun hH (H.symm x)
    simp only [Pi.sub_apply,id_eq,Equiv.apply_symm_apply] at h1 h2
    change D (H.symm x) - x = v (H.symm x)
    rw [← sub_sub_sub_cancel_right (D (H.symm x)) x (H.symm x),h1,h2,sub_sub_cancel]
  have hi := hsmall.inv hs
  refine ⟨G,H,(inv_mul_cancel_right D H).symm,hH,hg,⟨hD.supp.mul hi.supp,
    hD.regular.comp hi.regular,hi.back.comp hD.back,?_⟩,hsmall,hflat,hvsize⟩
  rw [hg]
  intro x
  have hb : Rapid.At ((H.symm : X → X) - id) r x 1 := (hi.size x).mono le_rfl hs
  simpa only [mul_one] using Calculus.comp hv' hsmall.back (hvsize _) hb le_rfl

end Critical.Extend
