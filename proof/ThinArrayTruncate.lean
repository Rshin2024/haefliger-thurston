import ThinArrayExterior
import AffinePlotOpen

/-!
# Compact truncations of a rapidly converging background array

When smooth cutoffs are one on the smaller zone and zero outside
the larger zone, their products with a background displacement define
actual diffeomorphisms on a tail. The result preserves the background
on the smaller zone and fixes every point fixed by the background.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter Metric Real
open scoped ContDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Weight I}
  {w : Witness a} {u : I → E → E} {x : I → Equiv.Perm E}

def BoundedField (u : I → E → E) :=
  ∀ᶠ i in cofinite, ∃ R : ℝ, ∀ z, R < ‖z‖ → u i z = 0

lemma Field.realize [FiniteDimensional ℝ E] (h : Field w u) (hc : BoundedField u) :
    ∃ y : I → Equiv.Perm E, Fast w y ∧ ∀ᶠ i in cofinite, ∀ z, y i z = z + u i z := by
  classical
  let attainable (i : I) := ∃ g : Diff E, move g = u i
  have he : ∀ᶠ i in cofinite, attainable i := by
    filter_upwards [h.small 1 (by norm_num : (0:ℝ) < 1/2),hc] with i hi hr
    obtain ⟨R,hR⟩ := hr
    have hd (z) : ‖fderiv ℝ (u i) z‖ ≤ 1/2 := by
      simpa only [norm_iteratedFDeriv_one] using hi z 1 le_rfl
    obtain ⟨g,_,hg⟩ := AffinePlot.single_shift (h.smooth i) hR hd
    refine ⟨g,?_⟩
    funext z
    rw [move_apply,hg,add_sub_cancel_left]
  let g (i : I) := if q : attainable i then q.choose else 1
  have h₀ : ∀ᶠ i in cofinite, move (g i) = u i := by
    filter_upwards [he] with i hi
    unfold g
    rw [dite_eq_left hi]
    exact hi.choose_spec
  have h₁ : Decays w.val g := by
    apply decays_of_eventual
    intro n
    obtain ⟨b,hb,hk⟩ := h.norm n
    exact ⟨b,hb,h₀.mono (fun i hi => hi.symm ▸ hk i)⟩
  refine ⟨_,underlying_fast (h₁.both w.diverge),?_⟩
  filter_upwards [h₀] with i hi
  intro z
  change g i • z = _
  rw [← hi,move_apply,add_sub_cancel]

namespace Region

def Cuttable (U : Region a E) : Prop :=
  ∀ (w : Witness a) (R : ℝ), 0 ≤ R → ∃ (S : ℝ) (c : I → E → ℝ), 0 ≤ S ∧
    CostField w c ∧ ∀ᶠ i in cofinite,
      (∀ z ∈ U.zone w R i, c i z = 1) ∧ (∀ z ∉ U.zone w S i, c i z = 0) ∧
      ∃ L : ℝ, ∀ z ∈ U.zone w S i, ‖z‖ ≤ L

variable [FiniteDimensional ℝ E] {U V : Region a E}

theorem Cuttable.localize (hc : U.Cuttable) (h : Fast w x) {R : ℝ} (hr : 0 ≤ R) :
    ∃ y : I → Equiv.Perm E, Fast w y ∧ U.Fits w y ∧
      ∀ᶠ i in cofinite, (∀ z ∈ U.zone w R i, y i z = x i z) ∧
        ∀ z, x i z = z → y i z = z := by
  obtain ⟨S,c,hs,hc,he⟩ := hc w R hr
  have hb : BoundedField (fun i z => c i z • drift x i z) := by
    filter_upwards [he] with i hi
    obtain ⟨L,hL⟩ := hi.2.2
    exact ⟨L,fun z hz => by rw [hi.2.1 z (fun hz' => (hL z hz').not_gt hz),zero_smul]⟩
  obtain ⟨y,hy,hk⟩ := (h.1.smul hc).realize hb
  refine ⟨y,hy,⟨S,hs,?_⟩,?_⟩
  · filter_upwards [he,hk] with i hi hj
    intro z hz
    rw [hj,hi.2.1 z hz,zero_smul,add_zero]
  · filter_upwards [he,hk] with i hi hj
    constructor
    · intro z hz
      rw [hj,hi.1 z hz,one_smul,drift,add_sub_cancel]
    · intro z hz
      rw [hj,drift,hz,sub_self,smul_zero,add_zero]

end Region
end HaefligerThurston.ThinArray
