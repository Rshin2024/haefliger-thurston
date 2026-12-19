import SlitLayerSpectator

/-!
# Rectangular components of the open reserved region

The cells may vary with the slot. Half-widths have a common positive
lower bound. Distinct cells have disjoint interiors, with no need for
a positive distance between their closures.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Set Filter Metric Real
open ThinArray.Sheet (E)

variable {I D J P K : Type} [Fintype J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

structure Cells (I K J : Type) where
  center : K → I → J → ℝ
  width : K → I → J → ℝ
  floor : ℝ
  positive : 0 < floor
  lower : ∀ k i j, floor ≤ width k i j
  apart : ∀ k l, k ≠ l → ∀ i, ∃ j, width k i j + width l i j ≤
    |center k i j - center l i j|

namespace Cells

variable (R : Cells I K J)

omit [Fintype J] in
lemma width_pos (k : K) (i : I) (j : J) : 0 < R.width k i j :=
  R.positive.trans_le (R.lower k i j)

def centerAt (D P : Type) [NormedAddCommGroup D] [NormedAddCommGroup P]
    (k : K) (i : I) : E D J P := (0,R.center k i,0)

def quotient (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (k : K) (i : I) : E D J P →L[ℝ] (J → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x j => x.2.1 j / R.width k i j
    map_add' := fun _ _ => funext fun _ => add_div _ _ _
    map_smul' := fun c x => by
      funext j
      change (c*x.2.1 j)/R.width k i j = c*(x.2.1 j/R.width k i j)
      rw [mul_div_assoc] }

def test (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (k : K) : Test I (E D J P) (J → ℝ) where
  L := R.quotient D P k
  bound := R.floor⁻¹
  positive := inv_pos.mpr R.positive
  norm i := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr R.positive).le
    intro z
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_pos.mpr R.positive).le (norm_nonneg z))).mpr
    intro j
    change ‖z.2.1 j / R.width k i j‖ ≤ _
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (R.width_pos _ _ _),← div_eq_inv_mul]
    exact div_le_div₀ (norm_nonneg _) ((Sheet.coord_le z j).trans ((norm_fst_le _).trans (norm_snd_le _))) R.positive (R.lower _ _ _)

def room (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (k : K) : Shape I (E D J P) :=
  ⟨_,(R.test D P k).band_admissible⟩

def Open (k : K) (i : I) (z : E D J P) :=
  ∀ j, |z.2.1 j - R.center k i j| < R.width k i j

def Away (k : K) (i : I) (z : E D J P) :=
  ∃ j, R.width k i j ≤ |z.2.1 j - R.center k i j|

omit [Fintype J] [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
lemma disjoint {k l : K} (h : k ≠ l) (i : I) {z : E D J P} (hk : R.Open k i z) (hl : R.Open l i z) :
    False := by
  obtain ⟨j,hj⟩ := R.apart k l h i
  have he := abs_sub (z.2.1 j - R.center l i j) (z.2.1 j - R.center k i j)
  rw [sub_sub_sub_cancel_left] at he
  linarith [hk j,hl j]

lemma clearance {k : K} {i : I} {z : E D J P} {t r : ℝ}
    (hz : z - R.centerAt D P k i ∈ (R.room D P k).data.allows i t r) (j : J) :
    |z.2.1 j - R.center k i j| ≤ margin r * R.width k i j := by
  have he := ((R.test D P k).band_iff i t r _).mp hz
  have h := (norm_le_pi_norm _ j).trans he
  change ‖(z.2.1 j - R.center k i j) / R.width k i j‖ ≤ _ at h
  rwa [Real.norm_eq_abs,abs_div,abs_of_pos (R.width_pos _ _ _),div_le_iff₀ (R.width_pos _ _ _)] at h

lemma open_of_allowed {k : K} {i : I} {z : E D J P} {t r : ℝ}
    (hz : z - R.centerAt D P k i ∈ (R.room D P k).data.allows i t r) : R.Open k i z :=
  fun j => (R.clearance hz j).trans_lt (mul_lt_of_lt_one_left (R.width_pos _ _ _) (margin_lt r))

lemma away_of_near {k : K} {i : I} {z x : E D J P} {t r : ℝ}
    (hx : R.Away k i x) (he : dist z x < R.floor * exp (-r)) :
    z - R.centerAt D P k i ∉ (R.room D P k).data.allows i t r := by
  intro hz
  obtain ⟨j,hj⟩ := hx
  have hd := (Sheet.coord_dist z x j).trans_lt he
  have hf := R.clearance hz j
  rw [margin] at hf
  have hg := abs_sub (z.2.1 j - R.center k i j) (z.2.1 j - x.2.1 j)
  rw [sub_sub_sub_cancel_left] at hg
  linarith [mul_le_mul_of_nonneg_right (R.lower k i j) (exp_pos (-r)).le]

end Cells
end HaefligerThurston.ThinArray.Slit
