import PathsPhysical
import RapidLinear

/-!
# Conjugation of a periodic actor

The inverse displacement is independent only along the old space.
We first move it by the bounded ratio, so the large inverse scale
does not enter any derivative estimate in either direction.
-/

noncomputable section
namespace HaefligerThurston.Paths.Spectrum
open Real
open scoped ContDiff

variable {I E T : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : I → Space E} {xs : List I} {x y : Chart I E} {l r : ℝ}

def Independent (U : Space E) (u : T → E → E) :=
  ∀ t z w, z-w ∈ U → u t z = u t w

def actor (x y : Chart I E) (g : T → E → E) (t : T) (z : E) :=
  frame y (g t ((frame x).symm z))

lemma actor_comp (x y b : Chart I E) (f g : T → E → E) (t : T) (z : E) :
    actor y b g t (actor x y f t z) = actor x b (fun s => g s ∘ f s) t z := by
  simp [actor]

lemma actor_id (x : Chart I E) (t : T) (z : E) :
    actor x x (fun _ => id) t z = z := by simp [actor]

variable {u : T → E → E}

lemma EdgeData.forward (d : EdgeData V xs l r x y) (a : Independent (V x.owner) u) (t : T) (z : E) :
    actor x y (fun t z => z + u t z) t z = ratio x y z + frame y (u t z) := by
  rw [actor,map_add,a t _ z (d.start.motion z).2];rfl

lemma EdgeData.reverse (d : EdgeData V xs l r x y) (a : Independent (V x.owner) u) (t : T) (z : E) :
    actor y x (fun t z => z + u t z) t z =
      (ratio x y).symm z + frame x (u t ((ratio x y).symm z)) := by
  have h : (frame y).symm z - (ratio x y).symm z ∈ V x.owner :=
    by
      rw [← neg_sub]
      exact (V x.owner).neg_mem (d.start.motion ((frame y).symm z)).1
  rw [actor,map_add,a t _ _ h];rfl

lemma EdgeData.passive (d : EdgeData V xs l r x y) (a : Independent (V x.owner) u)
    (t : T) (z w : E) (h : z-w ∈ block x) :
    frame y (u t z) = frame y (u t w) ∧
    frame x (u t ((ratio x y).symm z)) = frame x (u t ((ratio x y).symm w)) := by
  refine ⟨congrArg _ (a t _ _ (d.start.allowed h)),congrArg _ (a t _ _ ?_)⟩
  rw [← map_sub]
  have e := d.ratio_on h
  have b : (ratio x y).symm (z-w) = (exp (lambda x-lambda y))⁻¹ • (z-w) := by
    apply (ratio x y).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,map_smul,e,inv_smul_smul₀ (exp_pos _).ne']
  rw [b]
  exact d.start.allowed ((block x).smul_mem _ h)

lemma EdgeData.translate (d : EdgeData V xs l r x y) (z : E) :
    (block x).starProjection (frame y z) = exp (-lambda y) • (block x).starProjection z := by
  rw [frame_apply d.finish.realized,shrink,← mul_apply_eq_comp]
  rw [scalar_right d.finish.flag (d.finish.profile.function (fun u => exp (-u))) d.start.listed
    (c:=exp (-lambda y)) (fun U h => by rw [d.finish.scalar U (h.trans d.blocks)])]
  rfl

variable [NormedAddCommGroup T] [NormedSpace ℝ T]

lemma EdgeData.translate_bound (d : EdgeData V xs l r x y) {F : T → E}
    (e : ContDiff ℝ ∞ F) (n : ℕ) (t : T) :
    ‖iteratedFDeriv ℝ n (fun z => (block x).starProjection (frame y (F z))) t‖ ≤
      exp (-l)*‖iteratedFDeriv ℝ n F t‖ := by
  let L := exp (-lambda y) • (block x).starProjection
  have eqn : (fun z => (block x).starProjection (frame y (F z))) = L ∘ F := by
    funext z;exact d.translate _
  rw [eqn]
  apply (L.norm_iteratedFDeriv_comp_left e.contDiffAt (by simp)).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold L
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_right (exp_pos _).le (block x).starProjection_norm_le).trans
    (exp_le_exp.mpr (neg_le_neg d.finish.level))

lemma VertexData.variation_bound (d : VertexData V xs l r x) {F : T → E}
    (e : ContDiff ℝ ∞ F) (n : ℕ) (t : T) :
    ‖iteratedFDeriv ℝ n (fun z => frame x (F z)) t‖ ≤
      (2*(xs.length:ℝ)+1)*‖iteratedFDeriv ℝ n F t‖ := by
  apply ((frame x).toContinuousLinearMap.norm_iteratedFDeriv_comp_left
    e.contDiffAt (n:=n) (by simp)).trans
  exact mul_le_mul_of_nonneg_right d.cost.1 (norm_nonneg _)

omit [FiniteDimensional ℝ E] in
lemma precompose {F : T → E} (e : ContDiff ℝ ∞ F) (L : T →L[ℝ] T) (n : ℕ) (t : T) :
    ‖iteratedFDeriv ℝ n (F ∘ L) t‖ ≤ ‖iteratedFDeriv ℝ n F (L t)‖ * ‖L‖^n := by
  rw [L.iteratedFDeriv_comp_right e t (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const, Finset.card_univ,Fintype.card_fin]

end HaefligerThurston.Paths.Spectrum
