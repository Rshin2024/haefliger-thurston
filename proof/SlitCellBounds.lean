import SlitCellResults

/-!
# Uniform collar and radius interpretation in absolute coordinates

A single allowance parameter gives a positive absolute margin in
every cell. Conversely any common compact radius, positive margin
and strip-width coefficient are admitted by an appropriate allowance.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Cells
open Rapid Set Filter Real AffinePlot
open ThinArray.Sheet (E)

variable {I D J P K Q H : Type} [Fintype J] [Fintype K]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {a : Weight I} {n : ℕ} (R : Cells I K J)
  (B : H → Coordinates I (E D J P) (ℝ × Q)) (j : H)

def allowed (s : Finset H) (w : Witness a) (T δ : ℝ) (i : I) : Set (E D J P) :=
  {z | ‖z‖ ≤ T ∧ (∃ k, ∀ l, |z.2.1 l - R.center k i l| + δ ≤ R.width k i l) ∧
    (‖((B j).e i z).1‖ ≤ exp (-w.val i)*T ∨ ∃ l ∈ s, ‖((B l).e i z).1‖ ≤ exp (-w.val i)*T)}

omit [Fintype K] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
lemma center_bound (h : R.Bounded) (k : K) (i : I) : ‖R.centerAt D P k i‖ ≤ 1 := by
  change ‖((0:D),R.center k i,(0:P))‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def,norm_zero,norm_zero]
  refine max_le zero_le_one (max_le ?_ zero_le_one)
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro l
  rw [Real.norm_eq_abs]
  linarith [h k i l,R.width_pos k i l]

theorem inner (h : R.Bounded) (hc : R.Centered B) (s : Finset H)
    (w : Witness a) {r : ℝ} (hr : 0 ≤ r) (i : I) :
    ((R.layers B j a).patch s).area.zone w r i ⊆
      R.allowed B j s w (r+1) (R.floor*exp (-r)) i := by
  intro z hz
  obtain ⟨k,hz,he,hd⟩ := (R.zone_iff B j hc _ _ _ hr i z).mp hz
  refine ⟨(norm_le_norm_sub_add z _).trans (add_le_add hz (R.center_bound h k i)),⟨k,?_⟩,?_⟩
  · intro l
    have hh := he l
    rw [margin] at hh
    linarith [mul_le_mul_of_nonneg_right (R.lower k i l) (exp_pos (-r)).le]
  have hm := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (a:=r) zero_le_one) (exp_pos (-w.val i)).le
  exact hd.imp (fun u => u.trans hm) (fun ⟨l,hl,e⟩ => ⟨l,hl,e.trans hm⟩)

theorem outer (h : R.Bounded) (hc : R.Centered B) (s : Finset H)
    (w : Witness a) {T δ : ℝ} (ht : 0 ≤ T) (hd : 0 < δ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ i, R.allowed B j s w T δ i ⊆
      ((R.layers B j a).patch s).area.zone w r i := by
  obtain ⟨r,hr,he⟩ := ((eventually_ge_atTop (T+1)).and
    (tendsto_exp_neg_atTop_nhds_zero.eventually_le_const hd)).exists
  have hr' : 0 ≤ r := by linarith
  refine ⟨r,hr',?_⟩
  rintro i z ⟨hz,⟨k,hk⟩,hn⟩
  apply (R.zone_iff B j hc _ _ _ hr' i z).mpr
  refine ⟨k,((norm_sub_le _ _).trans (add_le_add hz (R.center_bound h k i))).trans hr,?_,?_⟩
  · intro l
    have hw : R.width k i l ≤ 1 := by linarith [h k i l,abs_nonneg (R.center k i l)]
    rw [margin]
    linarith [hk l,mul_le_of_le_one_right (exp_pos (-r)).le hw]
  have hm := mul_le_mul_of_nonneg_left (show T ≤ r by linarith) (exp_pos (-w.val i)).le
  exact hn.imp (fun u => u.trans hm) (fun ⟨l,hl,e⟩ => ⟨l,hl,e.trans hm⟩)

end HaefligerThurston.ThinArray.Slit.Cells
