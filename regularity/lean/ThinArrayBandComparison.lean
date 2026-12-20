import ThinArraySqueezeAction
import ThinArrayRestricted

/-!
# Vertical comparison with a genuine reserved sheet

The support map that shrinks an arbitrary finite filling is allowed
to depend on that filling and its boundary. No uniform chart extending
to the endpoints of the sheet is needed.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter Metric Tail Tail.Bar

variable {I D Q P : Type} [NormedAddCommGroup D] [NormedAddCommGroup Q]
  [NormedAddCommGroup P] [NormedSpace ℝ D] [NormedSpace ℝ Q] [NormedSpace ℝ P]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ Q] [FiniteDimensional ℝ P]
  {a : Weight I} {p n : ℕ}

def bandInclusion (a : Weight I) (D Q P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] :
    (band a D Q P).mark →* (thinRegion a D (Q × P)).mark :=
  Subgroup.inclusion band_le

theorem shrink_band (a : Weight I) (D Q P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    CanShrink (bandInclusion a D Q P) := by
  intro s t
  obtain ⟨w,R,hr,hR⟩ := Region.list_zone s
  obtain ⟨v,L,hl,hL⟩ := Region.list_zone t
  obtain ⟨g,hg,he⟩ := squeeze_into D Q P (margin_pos (show 0 < R+1 by linarith))
    (margin_mono (show R+1 < R+2 by linarith)) (show 0 < L+1 by linarith)
  obtain ⟨φ,hφ⟩ := hg.endomorphism a
  refine ⟨φ,?_,?_⟩
  · intro x hx
    apply Subtype.ext
    apply Subtype.ext
    rw [hφ]
    apply (hR x hx).fixed_by
    intro i z hz
    exact hg.fixed z ((band_zone.mp hz).2.trans (margin_mono.monotone (by linarith)))
  · intro y hy
    let B := max L (R+2)
    have hB : 0 ≤ B := hl.trans (le_max_left ..)
    have h₀ : (φ y).val ∈ (band a D Q P).mark := by
      apply (hL _ hy).conjugate (hφ y) hB
      intro i z hz
      have hs := mem_closedBall_zero_iff.mp (box_ball (v.nonneg i) hl hz)
      exact band_zone.mpr ⟨box_le le_rfl hl (le_max_left ..) (hg.maps _ _ hz),
        (he z (by linarith)).trans (margin_mono.monotone (le_max_right ..))⟩
    exact ⟨⟨(φ y).val,h₀⟩,rfl⟩

theorem band_vanishing (h : Vanishes (tails a D (Q × P)) p) :
    Vanishes (band a D Q P).mark p :=
  restrict_vanishing (Subgroup.inclusion_injective band_le) (shrink_band a D Q P) (thin_vanishing h)

theorem band_comparison (hp : 0 < p) (h : Vanishes (tails a D (Q × P)) p) (hn : n ≤ p) :
    Function.Bijective (Discrete.inclusion (band a D Q P).mark n) :=
  Discrete.inclusion_bijective _ hp ((vanishes_iff _ _).mp (band_vanishing h))
    (band_cuttable a D Q P).cutoff hn

theorem band_selected_vanishes {J : Type} (hp : 0 < p) (h : Vanishes (tails a D (Q × P)) p)
    {S : J → I → Set (Space D Q P)} (hs : Selected (band a D Q P) S) (j : J) (hn : n ≤ p) :
    Subsingleton (Homology (Discrete.selected (band a D Q P).mark
      (fun j => (exterior a (S j)).mark)) n) :=
  hs.vanishing hp (band_vanishing h) j hn

theorem reserved_comparison_two (a : Weight I) (D Q P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (hn : n ≤ 2) :
    Function.Bijective (Discrete.inclusion (band a D Q P).mark n) :=
  band_comparison (by decide : 0 < 2) (vanishes_two a D (Q × P)) hn

theorem reserved_selected_two (a : Weight I) (D Q P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (hn : n ≤ 2) :
    Subsingleton (Homology (Discrete.selected (band a D Q P).mark
      (fun _ : Unit => (exterior a (fun _ => sheet D Q P)).mark)) n) :=
  band_selected_vanishes (by decide : 0 < 2) (vanishes_two a D (Q × P))
    (band_selected _ _ _ _) () hn

end HaefligerThurston.ThinArray
