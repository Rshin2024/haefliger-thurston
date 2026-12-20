import Orbit.MDefs
import Orbit.AInterface

/-!
# Evaluation on a finite integral bar relation

Evaluation of a bar cochain is additive on chains. If only the identity
permutation contributes to one torus and all other tori evaluate to zero,
the corresponding coefficient of any boundary must vanish.
-/

noncomputable section
namespace HTOrbit.M
open Equiv

variable {G : Type} {p : ℕ}

private def evalBar (ω : (Fin p → G) → ℝ) : Bar G p →+ ℝ :=
  Finsupp.liftAddHom fun a => (smulAddHom ℤ ℝ).flip (ω a)

private lemma eval_single (ω : (Fin p → G) → ℝ) (a : Fin p → G) :
    evalBar ω (Finsupp.single a (1 : ℤ)) = ω a := by
  rw [evalBar, Finsupp.liftAddHom_apply_single, AddMonoidHom.flip_apply,
    smulAddHom_apply, one_smul]

private lemma eval_bd [Mul G] (ω : (Fin p → G) → ℝ) (a : Fin (p+1) → G) :
    evalBar ω (bd a) = ∑ j : Fin (p+2), (-1 : ℝ)^j.val * ω (face j a) := by
  simp only [bd, map_sum, map_zsmul, eval_single, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

private lemma eval_torus (ω : (Fin p → G) → ℝ) (a : Fin p → G)
    (hz : ∀ σ : Perm (Fin p), σ ≠ 1 → ω (a ∘ σ) = 0) :
    evalBar ω (torus a) = ω a := by
  simp only [torus, map_sum, map_zsmul, eval_single]
  rw [Finset.sum_eq_single_of_mem (1 : Perm (Fin p)) (Finset.mem_univ _)]
  · simp
  · intro σ _ hσ
    rw [hz σ hσ, smul_zero]

private lemma eval_contradiction [Mul G] {l k : ℕ} (z : Fin l → ℤ) (w : Fin k → ℤ)
    (F : Fin l → Fin p → G) (a : Fin k → Fin (p+1) → G) (i : Fin l) (hi : z i ≠ 0)
    (ω : (Fin p → G) → ℝ)
    (hb : ∀ j, (∑ q : Fin (p+2), (-1 : ℝ)^q.val * ω (face q (a j))) = 0)
    (hne : ω (F i) ≠ 0) (hp : ∀ σ : Perm (Fin p), σ ≠ 1 → ω (F i ∘ σ) = 0)
    (hq : ∀ j, j ≠ i → ∀ σ : Perm (Fin p), ω (F j ∘ σ) = 0)
    (he : (∑ j, z j • torus (F j)) = ∑ j, w j • bd (a j)) : False := by
  have ht := congrArg (evalBar ω) he
  simp only [map_sum, map_zsmul, eval_bd, hb, smul_zero, Finset.sum_const_zero] at ht
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at ht
  · rw [eval_torus ω (F i) hp, zsmul_eq_mul] at ht
    exact mul_ne_zero (Int.cast_ne_zero.mpr hi) hne ht
  · intro j _ hji
    simp only [torus, map_sum, map_zsmul, eval_single, hq j hji, smul_zero,
      Finset.sum_const_zero]

/-- A finite hypothetical filling fixes all letters needed by the detector.
The selected torus is the only one with a nonzero evaluation. -/
theorem obstruction {d : Shape} {l k : ℕ} {z : Fin l → ℤ} {w : Fin k → ℤ}
    {F : Fin l → Fin d.p → Maps d} (det : GDetect d) (i : Fin l) (hi : z i ≠ 0)
    {f : Fin d.p → Maps d} (hu : ∀ j t, uniformD (F j t)) (hf : ∀ t, uniformD (f t))
    (hsep : ∀ a b, a ≠ b → ∀ n x, F i a n x = x ∨ F i b n x = x)
    (hm : ∀ t, flat (forms (F i t) - forms (f t))) (hex : Experiment f)
    (hq : ∀ j, j ≠ i → ∀ t, flat (forms (F j t)))
    (h : ArrFills (d:=d) (∑ j, z j • torus (F j)) k w) : False := by
  classical
  obtain ⟨a, ha, he⟩ := h
  let H := Finset.univ.image (fun t : Fin k × Fin (d.p+1) => a t.1 t.2)
  have mem (j t) : a j t ∈ H := Finset.mem_image.mpr ⟨(j,t), Finset.mem_univ _, rfl⟩
  have goodH : ∀ g ∈ H, uniformD g := by
    intro g hg
    obtain ⟨⟨j,t⟩, _, rfl⟩ := Finset.mem_image.mp hg
    exact ha j t
  obtain ⟨ω, hb, hp, hz⟩ := det (F i) f (hu i) hf hsep hm hex H goodH
  have hone : ω (F i) = 1 := by simpa using hp 1
  refine eval_contradiction z w F a i hi ω (fun j => hb (a j) (mem j))
    (hone.trans_ne one_ne_zero) ?_ ?_ he
  · intro σ hσ
    exact (hp σ).trans (ite_eq_right hσ)
  · intro j hj σ
    exact hz (F j ∘ σ) (fun t => hu j (σ t)) ⟨0, hq j hj (σ 0)⟩

end HTOrbit.M
