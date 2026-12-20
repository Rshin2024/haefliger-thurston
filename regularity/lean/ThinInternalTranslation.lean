import ThinInternalPerturb

/-!
# Translations of the narrow coordinates by passive-dependent fields

The given estimates are rapid at the original proper weight on each
compact ball. No separate faster witness is assumed.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Real Filter Metric Set Placement.Linear
open scoped ContDiff

variable {I E F X D P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {A : I → ℝ} {a : Weight I} {f : I → E → F} {η : I → P → D} {p : ℕ}

namespace LocalRapid

lemma pre (h : LocalRapid A f) (L : X →L[ℝ] E) :
    LocalRapid A (fun i => f i ∘ L) := by
  refine ⟨fun i => (h.smooth i).comp L.contDiff,?_⟩
  intro R hr n
  obtain ⟨b,hb,he⟩ := h.bounds (‖L‖*R) (by positivity) n
  refine ⟨_,rate_scale (show 0 ≤ (‖L‖+1)^n by positivity) hb,?_⟩
  intro i x hx k hk
  have hL : L x ∈ closedBall (0:E) (‖L‖*R) := mem_closedBall_zero_iff.mpr
    ((L.le_opNorm x).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)))
  rw [L.iteratedFDeriv_comp_right (h.smooth i) x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm _ (b i)]
  exact mul_le_mul (he i _ hL k hk)
    ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (norm_nonneg _)) hk))
    (by positivity) (he i _ hL).nonneg

lemma post (h : LocalRapid A f) (L : F →L[ℝ] X) :
    LocalRapid A (fun i => L ∘ f i) := by
  refine ⟨fun i => L.contDiff.comp (h.smooth i),?_⟩
  intro R hr n
  obtain ⟨b,hb,he⟩ := h.bounds R hr n
  refine ⟨_,rate_scale (norm_nonneg L) hb,?_⟩
  intro i x hx k hk
  exact (L.norm_iteratedFDeriv_comp_left (h.smooth i).contDiffAt (by simp)).trans
    (mul_le_mul_of_nonneg_left (he i x hx k hk) (norm_nonneg _))

lemma neg (h : LocalRapid A f) : LocalRapid A (fun i => -f i) :=
  h.post (-ContinuousLinearMap.id ℝ F)

def shift (h : LocalRapid A η) (t : ℝ) (i : I) : Spatial (D × P) where
  perm := {
    toFun := fun z => (z.1 + t • η i z.2,z.2)
    invFun := fun z => (z.1 - t • η i z.2,z.2)
    left_inv := fun _ => Prod.ext (add_sub_cancel_right _ _) rfl
    right_inv := fun _ => Prod.ext (sub_add_cancel _ _) rfl }
  smooth := (contDiff_fst.add (contDiff_const.smul
    ((h.smooth i).comp contDiff_snd))).prodMk contDiff_snd
  inverse := (contDiff_fst.sub (contDiff_const.smul
    ((h.smooth i).comp contDiff_snd))).prodMk contDiff_snd

lemma shift_at (h : LocalRapid A η) (i : I) (z : D × P) :
    (h.shift 1 i).perm z = (z.1 + η i z.2,z.2) := by simp [shift]

theorem shift_small (h : LocalRapid a.val η) : Small a (h.shift 1) := by
  let L := ContinuousLinearMap.inl ℝ D P
  let J := ContinuousLinearMap.snd ℝ D P
  have h₀ := (h.pre J).post L
  have e : displacement (h.shift 1) = fun i => L ∘ (η i ∘ J) := by
    funext i z
    rw [displacement,h.shift_at]
    exact Prod.ext (add_sub_cancel_left _ _) (sub_self _)
  have e' : displacement (fun i => (h.shift 1 i).rev) = fun i => -(L ∘ (η i ∘ J)) := by
    funext i z
    change (z.1 - (1:ℝ) • η i z.2,z.2) - z = -(η i z.2,0)
    simp [Prod.ext_iff,sub_eq_add_neg,add_comm]
  exact ⟨e.symm ▸ h₀,e'.symm ▸ h₀.neg⟩

theorem shift_reachable (h : LocalRapid a.val η) (i : I) : Reachable (h.shift 1 i) := by
  refine ⟨fun t => h.shift t i,?_,?_,rfl⟩
  · exact (contDiff_snd.fst.add (contDiff_fst.smul
      ((h.smooth i).comp contDiff_snd.snd))).prodMk contDiff_snd.snd
  apply Equiv.ext
  intro z
  change (z.1 + (0:ℝ) • η i z.2,z.2) = z
  rw [zero_smul,add_zero]

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]
  {Y : Type} [AddCommGroup Y] {Z : Assembly.Complex Y}

theorem shift_smooth (h : LocalRapid a.val η) (low : Lower a D P (p+1))
    (z : (family a D P).complex.H (p+1)) :
    h.shift_small.motion.simplices.chain.map (p+1) z = z :=
  h.shift_small.trivial_smooth low h.shift_reachable z

theorem shift_placed (h : LocalRapid a.val η) (low : Lower a D P (p+1))
    (K : Assembly.Packing (slots a D P) Z (p+1)) (z : (slots a D P).Q.H (p+1)) :
    K.value (h.shift_small.motion.projected.map (p+1) z) = K.value z :=
  h.shift_small.motion.placed (h.shift_smooth low) K z

theorem shift_placed_two (h : LocalRapid a.val η)
    (K : Assembly.Packing (slots a D P) Z 2) (z : (slots a D P).Q.H 2) :
    K.value (h.shift_small.motion.projected.map 2 z) = K.value z :=
  h.shift_placed (below_two _ _ _) K z

end LocalRapid
end HaefligerThurston.ThinArray.Internal
