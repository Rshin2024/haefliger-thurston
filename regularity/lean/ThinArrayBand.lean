import ThinArrayVertical

/-!
# A reserved sheet in product coordinates

The reserved directions lie strictly inside a fixed open unit ball
with a uniform margin. With their maximum norm, finitely many
coordinates give a rectangular sheet. The other passive directions
are unrestricted except for the usual common compact support.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter Set Real Metric
open scoped ContDiff

variable {I D Q P : Type} [NormedAddCommGroup D] [NormedAddCommGroup Q]
  [NormedAddCommGroup P] {a : Weight I} {R S : ℝ}

abbrev Space (D Q P : Type) := D × Q × P

def margin (R : ℝ) := 1 - exp (-R)

lemma margin_mono : StrictMono margin :=
  fun _ _ h => sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg h)) _

lemma margin_lt (R : ℝ) : margin R < 1 := sub_lt_self _ (exp_pos _)

lemma margin_pos (h : 0 < R) : 0 < margin R :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))

def sheet (D Q P : Type) [NormedAddCommGroup Q] : Set (Space D Q P) :=
  {z | ‖z.2.1‖ < 1}

def collar (a : Weight I) (D Q P : Type) [NormedAddCommGroup D]
    [NormedAddCommGroup Q] [NormedAddCommGroup P] : Region a (Space D Q P) where
  zone _ R _ := {z | ‖z.2.1‖ ≤ margin R}
  grow := by
    intro _ _ _ R S _ h i z hz
    exact le_trans hz (margin_mono.monotone h)
  slack w R h := by
    have hm : 0 < margin (R+1) - margin R := sub_pos.mpr (margin_mono (by linarith))
    refine ⟨R+1,by linarith,?_⟩
    filter_upwards [witness_small w hm] with i hi
    intro z hz y hy
    change ‖z.2.1‖ ≤ margin R at hz
    rw [Prod.dist_eq,Prod.dist_eq] at hy
    have hn := le_of_max_le_left (le_of_max_le_right hy)
    rw [dist_eq_norm] at hn
    linarith [norm_le_norm_sub_add y.2.1 z.2.1]

def band (a : Weight I) (D Q P : Type) [NormedAddCommGroup D]
    [NormedAddCommGroup Q] [NormedAddCommGroup P] :=
  (thinRegion a D (Q × P)).inter (collar a D Q P)

lemma band_zone {w : Witness a} {i : I} {z : Space D Q P} :
    z ∈ (band a D Q P).zone w R i ↔ z ∈ box D (Q × P) (w.val i) R ∧ ‖z.2.1‖ ≤ margin R :=
  Iff.rfl

lemma band_sheet {w : Witness a} {i : I} :
    (band a D Q P).zone w R i ⊆ sheet D Q P :=
  fun _ h => (band_zone.mp h).2.trans_lt (margin_lt _)

lemma band_selected (a : Weight I) (D Q P : Type) [NormedAddCommGroup D]
    [NormedAddCommGroup Q] [NormedAddCommGroup P] :
    Selected (band a D Q P) (fun (_ : Unit) _ => sheet D Q P) :=
  fun _ _ _ => Eventually.of_forall (fun _ _ h _ => band_sheet h)

variable [NormedSpace ℝ D] [NormedSpace ℝ Q] [NormedSpace ℝ P]

def reserved (D Q P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Space D Q P →L[ℝ] Q :=
  (ContinuousLinearMap.fst ℝ Q P).comp (ContinuousLinearMap.snd ℝ D (Q × P))

lemma band_le : (band a D Q P).mark ≤ (thinRegion a D (Q × P)).mark :=
  Region.Subset.le (fun _ _ _ _ => Set.inter_subset_left)

theorem band_cuttable (a : Weight I) (D Q P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    (band a D Q P).Cuttable := by
  intro w R hr
  obtain ⟨S,c,hs,hc,hS⟩ := thin_cuttable a D (Q × P) w R hr
  let ψ : ContDiffBump (0:Q) :=
    ⟨margin (R+1),margin (R+2),margin_pos (by linarith),margin_mono (by linarith)⟩
  let L := reserved D Q P
  have hk : CostField w (fun _ => ψ ∘ L) :=
    CostField.linear ψ.contDiff ψ.hasCompactSupport (fun _ => L)
      (Moderate.const w.val (norm_nonneg L))
  let B := max S (R+2)
  have hb : 0 ≤ B := hs.trans (le_max_left ..)
  refine ⟨B,_,hb,hc.mul hk,?_⟩
  filter_upwards [hS] with i hi
  refine ⟨?_,?_,B,fun z hz => mem_closedBall_zero_iff.mp
    (box_ball (w.nonneg i) hb (band_zone.mp hz).1)⟩
  · intro z hz
    have hu : L z ∈ closedBall (0:Q) ψ.rIn :=
      mem_closedBall_zero_iff.mpr ((band_zone.mp hz).2.trans (margin_mono.monotone (by linarith)))
    rw [Pi.mul_apply,Function.comp_apply,hi.1 z (band_zone.mp hz).1,ψ.one_of_mem_closedBall hu,
      one_mul]
  · intro z hz
    rw [Pi.mul_apply,Function.comp_apply]
    by_cases he : z ∈ (thinRegion a D (Q × P)).zone w S i
    · have hn : margin B < ‖z.2.1‖ := not_le.mp (fun le => hz (band_zone.mpr
        ⟨box_le le_rfl hs (le_max_left ..) he,le⟩))
      have hout : ψ.rOut ≤ dist (L z) 0 := by
        rw [dist_zero_right]
        exact (margin_mono.monotone (le_max_right ..)).trans hn.le
      rw [ψ.zero_of_le_dist hout,mul_zero]
    · rw [hi.2.1 _ he,zero_mul]

end HaefligerThurston.ThinArray
