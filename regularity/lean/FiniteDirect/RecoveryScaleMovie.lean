import FiniteDirect.RecoveryScaleData
import FiniteDirect.FoldEndMove

/-! Spatial pullback by positive homotheties is chain homotopic to the identity.
The direct prism is used on the given input cycle. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery.Scale

open FiniteTransport FiniteTransport.Box FiniteTransport.Box.Fold Filter
open FiniteOrderTools Strip
open FiniteOrderTools.FiniteGerms.Front (unit_of_injective)
open scoped Topology ContDiff unitInterval

variable {n k : ℕ} {c : ℝ}

def ratio (c t : ℝ) : ℝ := 1 - t + t*c

omit [FiniteDirect.Regularity] in
theorem ratio_bounds (hc : 0 < c) (h1 : c ≤ 1) (t : I) :
    0 < ratio c t.val ∧ ratio c t.val ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left h1 t.property.1
  have e := mul_le_mul_of_nonneg_right t.property.2 (sub_nonneg.mpr h1)
  unfold ratio
  constructor <;> linarith

omit [FiniteDirect.Regularity] in
theorem homothety_unit (hc : 0 < c) (x : E n) :
    IsUnit (fderiv ℝ (fun y : E n => c • y) x) := by
  have h : HasFDerivAt (fun y : E n => c • y) (c • ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id _).const_smul c
  rw [h.fderiv]
  apply unit_of_injective
  intro u v huv
  change c • u = c • v at huv
  exact (smul_right_injective _ hc.ne') huv

def motion (n : ℕ) (hc : 0 < c) (h1 : c ≤ 1) : Move (unitRegion n) where
  f t x := ratio c t • x
  smooth := by
    have h : ContDiff ℝ FiniteDirect.order (fun z : ℝ × E n => ratio c z.1) :=
      (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)
    exact h.smul contDiff_snd
  start x := by simp [ratio]
  maps t _ hx := cube_maps (ratio_bounds hc h1 t).1 (ratio_bounds hc h1 t).2 hx
  fixed _ hx := False.elim hx
  invert t x _ := homothety_unit (ratio_bounds hc h1 t).1 x

omit [FiniteDirect.Regularity] in
theorem empty_walls (n : ℕ) : (unitRegion n).B ⊆ (unitRegion n).K := Set.empty_subset _

lemma travel_final (hc : 0 < c) (h1 : c ≤ 1) (p : Spot n k) :
    ((motion n hc h1).travel (fun _ => true) p).2 = c • p.2 := by
  rw [Move.travel_end]
  simp [motion,ratio]

theorem shrink_tracks (hc : 0 < c) (h1 : c ≤ 1) (u : Cube n k) :
    Tracks (shrink hc h1 u) u ((motion n hc h1).travel (fun _ => true)) := by
  intro p hp
  apply Matches.congr_left (T := rescale c (rep u)) _ (shrink_rep hc h1 u p.1 p.2 hp)
  apply Eventually.of_forall
  intro q
  unfold same
  rw [travel_final,travel_final]
  change c⁻¹ • rep u q.1.1 q.2.1 (c • q.1.2) = q.2.2 ↔
    rep u q.1.1 q.2.1 (c • q.1.2) = c • q.2.2
  constructor
  · intro he
    rw [← he,smul_inv_smul₀ hc.ne']
  · intro he
    rw [he,inv_smul_smul₀ hc.ne']

theorem hom_final (hc : 0 < c) (h1 : c ≤ 1) (u : Cube n k) :
    ((motion n hc h1).hom (unit_compact n) (empty_walls n)).app
      (u,fun _ => true) = shrink hc h1 u :=
  ((motion n hc h1).exists_pull (unit_compact n) (empty_walls n) u
    (fun _ => true)).choose_spec.unique (shrink_tracks hc h1 u)

theorem prism (hc : 0 < c) (h1 : c ≤ 1) (z : (obj (unitRegion n)).Ch (k+1))
    (hz : (obj (unitRegion n)).d k z = 0) :
    ∃ w : (obj (unitRegion n)).Ch (k+2),
      (obj (unitRegion n)).d (k+1) w = (shrinkMap n hc h1).push (k+1) z - z :=
  Movie.to_map ((motion n hc h1).hom (unit_compact n) (empty_walls n)) _ z hz
    (fun u _ => ⟨(motion n hc h1).hom_start _ _ u,hom_final hc h1 u⟩)

end FiniteDirect.Recovery.Scale

