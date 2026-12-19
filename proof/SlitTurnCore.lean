import SlitTurn

/-!
# The common central subgroup for intersecting physical strips

All the comparisons are induced by inclusions. In particular changing
the distinguished direction introduces no unidentified automorphism.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Set Filter Real Metric Tail Tail.Bar Placement.Linear
open ThinArray.Internal.Comparison (Trivial)

variable {I E P G H K M : Type} [Group G] [Group H] [Group K] [Group M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {p : ℕ}

lemma transfer_square {f : G →* H} {g : K →* M} (e : G ≃* K) (d : H ≃* M)
    (he : g.comp e.toMonoidHom = d.toMonoidHom.comp f) (h : Function.Bijective (rmap f p)) :
    Function.Bijective (rmap g p) := by
  have q : ⇑(rmap g p) = (rmap d.toMonoidHom p) ∘ (rmap f p) ∘
      (rmap e.symm.toMonoidHom p) := by
    funext z
    rw [Function.comp_apply,Function.comp_apply,rmap_comp d.toMonoidHom f,
      ← he,← rmap_comp]
    exact congrArg (rmap g p) (rmap_inverse e.symm z).symm
  rw [q]
  exact (rmap_bijective d p).comp (h.comp (rmap_bijective e.symm p))

namespace Shape

lemma ball_zone (w : Witness a) {R : ℝ} (hr : 0 ≤ R) (i : I) {z : E} :
    z ∈ ((ball I E).solid a).zone w R i ↔ ‖z‖ ≤ exp (-w.val i)*R := by
  change z ∈ closedBall (0:E) R ∩ closedBall (0:E) (exp (-w.val i)*R) ↔ _
  rw [Set.mem_inter_iff,mem_closedBall_zero_iff,mem_closedBall_zero_iff]
  exact ⟨And.right,fun h => ⟨h.trans (mul_le_of_le_one_left hr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (w.nonneg i)))),h⟩⟩

def includeBall (U : Shape I E) (a : Weight I) : (ball I E).mark a →* U.mark a :=
  Subgroup.inclusion (U.ball_le a)

end Shape

namespace Coordinates

variable (B : Coordinates I E (ℝ × P)) (U : Shape I E)

def centerRegion (a : Weight I) (P : Type) [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] :=
  (Profile.core I P).region (Profile.coreOK I P) a

lemma center_forward (a : Weight I) :
    (Shape.ball I E).mark a ≤ (centerRegion a P).mark.comap (B.maps a) := by
  apply B.fits
  intro w R hr
  refine ⟨B.C*R,mul_nonneg B.positive.le hr,Eventually.of_forall (fun i z hz => ?_)⟩
  apply (Profile.core_zone _ _ _ (mul_nonneg B.positive.le hr)).mpr
  rw [mul_left_comm]
  exact (B.norm i z).trans (mul_le_mul_of_nonneg_left
    ((Shape.ball_zone w hr i).mp hz) B.positive.le)

lemma center_reverse (a : Weight I) :
    (centerRegion a P).mark ≤ ((Shape.ball I E).mark a).comap (B.rev.maps a) := by
  apply B.rev.fits
  intro w R hr
  refine ⟨B.C*R,mul_nonneg B.positive.le hr,Eventually.of_forall (fun i z hz => ?_)⟩
  apply (Shape.ball_zone w (mul_nonneg B.positive.le hr) i).mpr
  rw [mul_left_comm]
  exact (B.rev.norm i z).trans (mul_le_mul_of_nonneg_left
    ((Profile.core_zone w R i hr).mp hz) B.positive.le)

def centerTurn (a : Weight I) :
    (Shape.ball I E).mark a ≃* (centerRegion a P).mark :=
  B.restrict a _ _ (B.center_forward a) (B.center_reverse a)

def coreModel (a : Weight I) : Profile.Central a P ≃* (Shape.ball I E).mark a :=
  ((Profile.core I P).markEquiv (Profile.coreOK I P) a).trans (B.centerTurn a).symm

def model (a : Weight I) : (B.profile U).group a ≃* (B.strip.meet U).mark a :=
  ((B.profile U).markEquiv (B.profile_ok U) a).trans (B.turn U a).symm

lemma square (a : Weight I) :
    ((B.strip.meet U).includeBall a).comp (B.coreModel a).toMonoidHom =
      (B.model U a).toMonoidHom.comp ((B.profile U).includeCore a) := by
  apply MonoidHom.ext
  intro x
  exact Subtype.ext rfl

omit [FiniteDimensional ℝ E] in
theorem intersection_lower (low : ∀ b : Weight I, Lower b (ℝ × P) Trivial p) (a : Weight I) :
    Vanishes ((B.strip.meet U).mark a) p :=
  transfer_vanishing (B.model U a) ((B.profile U).lower (B.profile_ok U) low a)

theorem ball_bijective (hp : 0 < p) (low : ∀ b : Weight I, Lower b (ℝ × P) Trivial p)
    (a : Weight I) :
    Function.Bijective (rmap ((B.strip.meet U).includeBall a) p) :=
  transfer_square (B.coreModel a) (B.model U a) (B.square U a)
    ((B.profile U).core_bijective (B.profile_ok U) hp low a)

theorem ball_two (a : Weight I) : Function.Bijective (rmap ((B.strip.meet U).includeBall a) 2) :=
  B.ball_bijective U (by decide) (fun b => ThinArray.below_two b _ _) a

end Coordinates
end HaefligerThurston.ThinArray.Slit
