import ThinInternalDerivatives

/-!
# Passive isotopies and a spatially varying time parameter

The derivatives of the path and its inverse are only tested on
[0,1] times each compact ball. Outside those sets no uniform
estimates are imposed, even on the value of the isotopy.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Real Filter Metric Set
open scoped ContDiff

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a : Weight I}
  {u : I → ℝ → Equiv.Perm P} {A : I → ℝ}

structure Passive (a : Weight I) (u : I → ℝ → Equiv.Perm P) : Prop where
  start : ∀ i, u i 0 = 1
  image : ∀ R : ℝ, 0 ≤ R → ∃ S : ℝ, 0 ≤ S ∧ ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∀ y : P,
    ‖y‖ ≤ R → ‖u i t y‖ ≤ S
  forward : ∀ R : ℝ, 0 ≤ R → Jets a.val (fun _ => Icc (0:ℝ) 1 ×ˢ closedBall (0:P) R)
    (fun i p => u i p.1 p.2)
  inverse : ∀ R : ℝ, 0 ≤ R → Jets a.val (fun _ => Icc (0:ℝ) 1 ×ˢ closedBall (0:P) R)
    (fun i p => (u i p.1).symm p.2)

structure Clock (A : I → ℝ) (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  time : I → D → ℝ
  range : ∀ i x, time i x ∈ Icc (0:ℝ) 1
  jets : Jets A (fun _ => univ) time

def atEnd (a : Weight I) (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] :
    Clock a.val D :=
  ⟨fun _ _ => 1,fun _ _ => ⟨zero_le_one,le_rfl⟩,Jets.constant _ _ _⟩

namespace Passive

variable (h : Passive a u) (c : Clock A D)

private def parameter (i : I) (p : D × P) := (c.time i p.1,p.2)

private lemma parameter_jets (ha : ∀ i, 0 ≤ A i) (U : I → Set (D × P)) :
    Jets A U (parameter c) :=
  (c.jets.comp (Jets.linear A U (ContinuousLinearMap.fst ℝ D P)) ha
    (fun _ _ _ => mem_univ _)).pair (Jets.linear A U (ContinuousLinearMap.snd ℝ D P)) ha

omit [NormedSpace ℝ P] in
private lemma parameter_maps (i : I) {z : D × P} {R : ℝ} (hz : ‖z.2‖ ≤ R) :
    parameter c i z ∈ Icc (0:ℝ) 1 ×ˢ closedBall (0:P) R :=
  ⟨c.range _ _,mem_closedBall_zero_iff.mpr hz⟩

def frame (h : Passive a u) (c : Clock A D) (i : I) : Spatial (D × P) where
  perm := {
    toFun := fun z => (z.1,u i (c.time i z.1) z.2)
    invFun := fun z => (z.1,(u i (c.time i z.1)).symm z.2)
    left_inv := fun _ => Prod.ext rfl (Equiv.symm_apply_apply _ _)
    right_inv := fun _ => Prod.ext rfl (Equiv.apply_symm_apply _ _) }
  smooth := contDiff_fst.prodMk (((h.forward 0 le_rfl).smooth i).comp
    (((c.jets.smooth i).comp contDiff_fst).prodMk contDiff_snd))
  inverse := contDiff_fst.prodMk (((h.inverse 0 le_rfl).smooth i).comp
    (((c.jets.smooth i).comp contDiff_fst).prodMk contDiff_snd))

lemma frame_apply (i : I) (z : D × P) : (h.frame c i).perm z = (z.1,u i (c.time i z.1) z.2) := rfl

lemma cost (ha : ∀ i, 0 ≤ A i) (he : ∀ᶠ i in cofinite, a.val i ≤ A i) :
    Cost A (h.frame c) := by
  intro R hr n
  obtain ⟨S,hs,hS⟩ := h.image R hr
  let U : I → Set (D × P) := fun _ => closedBall 0 R
  let V : I → Set (D × P) := fun i => (h.frame c i).perm '' U i
  have hf : Jets A U (fun i => ⇑(h.frame c i).perm) :=
    (Jets.linear A U (ContinuousLinearMap.fst ℝ D P)).pair
      (((h.forward R hr).raise ha he).comp (parameter_jets c ha U) ha fun i z hz =>
        parameter_maps c i ((norm_snd_le _).trans (mem_closedBall_zero_iff.mp hz))) ha
  have hg : Jets A V (fun i => ⇑(h.frame c i).perm.symm) := by
    apply (Jets.linear A V (ContinuousLinearMap.fst ℝ D P)).pair
      (((h.inverse S hs).raise ha he).comp (parameter_jets c ha V) ha _) ha
    rintro i _ ⟨z,hz,rfl⟩
    exact parameter_maps c i (hS i _ (c.range _ _) _
      ((norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz)))
  obtain ⟨r,rr,hr'⟩ := hf.derivative n
  obtain ⟨s,ss,hs'⟩ := hg.derivative n
  exact ⟨_,_,rr,ss,hr',fun i z hz => hs' i _ ⟨z,hz,rfl⟩⟩

lemma boxes {b : Weight I} (w : Witness b) : Boxes w w (h.frame c) := by
  intro R hr
  obtain ⟨S,hs,hS⟩ := h.image R hr
  refine ⟨max R S,hr.trans (le_max_left ..),Eventually.of_forall (fun i z hz => ?_)⟩
  obtain ⟨hx,hy⟩ := box_iff.mp hz
  exact box_iff.mpr ⟨hx.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (exp_pos _).le),
    (hS _ _ (c.range _ _) _ hy).trans (le_max_right ..)⟩

def endpoint (h : Passive a u) (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] :=
  h.frame (atEnd a D)

lemma motion (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] :
    Motion a (h.endpoint D) where
  cost := h.cost (atEnd a D) (fun i => (a.positive i).le) (Eventually.of_forall (fun _ => le_rfl))
  adapt w := ⟨w,le_rfl,h.boxes (atEnd a D) w⟩

end Passive
end HaefligerThurston.ThinArray.Internal
