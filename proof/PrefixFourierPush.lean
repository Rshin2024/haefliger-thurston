import PrefixFourierSmooth
/-!
# Actual pushforward of a finite-band vector field

The input is specified by vanishing of Fourier coefficients outside a
Euclidean ball. The components may be complex, in particular the result
applies to the complexification of any real vector field.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Smooth Evaluation
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L M : ℝ}
  {f : Space ι → ℂ}

def band (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℝ) :=
  (box ι L).filter (fun k => ‖freq k‖ ≤ L)

lemma band_iff {k : ι → ℤ} : k ∈ band ι L ↔ ‖freq k‖ ≤ L :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨mem_box h,h⟩⟩

lemma band_size (ι : Type) [Fintype ι] [DecidableEq ι] (hL : 1 ≤ L) :
    ((band ι L).card : ℝ) ≤ (3*L)^Fintype.card ι :=
  (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans (count_box ι hL)

structure Trig (L : ℝ) (f : Space ι → ℂ) : Prop where
  continuous : Continuous f
  periodic : Periodic (standard ι) f
  vanishes : ∀ m, L < ‖freq m‖ → coeff f m = 0

lemma Trig.expansion (h : Trig L f) (x : Space ι) :
    f x = ∑ m ∈ band ι L, coeff f m * char (freq m) x := by
  have he (m) (hm : m ∉ band ι L) : coeff f m = 0 := h.vanishes m
    (lt_of_not_ge (mt band_iff.mpr hm))
  exact (sum_lift h.continuous h.periodic (summable_of_ne_finset_zero he) x).unique
    (hasSum_sum_of_ne_finset_zero fun m hm => by change coeff f m * char (freq m) x = _;rw [he m hm,zero_mul])

omit [DecidableEq ι] in
lemma coeff_bound (h : ∀ x, ‖f x‖ ≤ M) (k : ι → ℤ) :
    ‖coeff f k‖ ≤ M * volume.real (tile (standard ι)) := by
  apply norm_setIntegral_le_of_norm_le_const (ZSpan.fundamentalDomain_isBounded _).measure_lt_top
  intro x _
  rw [norm_mul,char_norm,one_mul]
  exact h x

omit [DecidableEq ι] in
lemma coeff_sum {α : Type} (S : Finset α) (F : α → Space ι → ℂ)
    (h : ∀ i ∈ S, Continuous (F i)) (m : ι → ℤ) :
    coeff (fun x => ∑ i ∈ S, F i x) m = ∑ i ∈ S, coeff (F i) m := by
  simp only [coeff,Lift.coefficient,Finset.mul_sum]
  exact integral_finsetSum _ fun i hi => on_tile (ι:=ι) (f:=fun y => char (-freq m) y * F i y) volume (standard ι)
    ((char_smooth (-freq m)).continuous.mul (h i hi))

omit [DecidableEq ι] in
lemma coeff_mul (a : ℂ) (f : Space ι → ℂ) (m : ι → ℤ) :
    coeff (fun x => a * f x) m = a * coeff f m := by
  rw [coeff,Lift.coefficient,coeff,Lift.coefficient,←integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_left_comm _ _ _)

abbrev Spectrum (ι : Type) [Fintype ι] := ι → Space ι → ℂ

namespace Lift
variable (Y : Lift (standard ι)) {v : Spectrum ι}

def component (v : Spectrum ι) (i j : ι) (x : Space ι) :=
  value (Y.h.symm x) (Y.J i j) • v j (Y.h.symm x)

def push (v : Spectrum ι) (i : ι) (x : Space ι) := ∑ j, Y.component v i j x

lemma component_cont (h : ∀ j, Trig L (v j)) (i j : ι) : Continuous (Y.component v i j) :=
  ((Smooth.smooth (Y.J i j)).continuous.comp Y.h.symm.continuous).smul
    ((h j).continuous.comp Y.h.symm.continuous)

lemma push_cont (h : ∀ j, Trig L (v j)) (i : ι) : Continuous (Y.push v i) :=
  continuous_finsetSum _ (fun j _ => Y.component_cont h i j)

lemma push_per (h : ∀ j, Trig L (v j)) (i : ι) :
    Periodic (standard ι) (Y.push v i) := by
  intro a x
  apply Finset.sum_congr rfl
  intro j _
  rw [component,component,Y.inverse_deck,(h j).periodic a]
  exact congrArg (fun c : ℝ => c • v j (Y.h.symm x)) (Y.J_per i j a _)

lemma pushed_cont (k : Space ι) (i j : ι) : Continuous (Y.pushed k i j) :=
  ((Smooth.smooth (Y.J i j)).continuous.comp Y.h.symm.continuous).smul
    ((char_smooth k).continuous.comp Y.h.symm.continuous)

lemma component_formula (h : ∀ j, Trig L (v j)) (i j : ι) :
    Y.component v i j =
      fun x => ∑ k ∈ band ι L, coeff (v j) k * Y.pushed (freq k) i j x := by
  funext x
  rw [component,(h j).expansion,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pushed,mul_smul_comm]

theorem push_formula (h : ∀ j, Trig L (v j)) (i : ι) (m : ι → ℤ) :
    coeff (Y.push v i) m =
      ∑ j, ∑ k ∈ band ι L, coeff (v j) k * coeff (Y.pushed (freq k) i j) m := by
  unfold push
  rw [coeff_sum _ _ (fun j _ => Y.component_cont h i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Y.component_formula h,coeff_sum (band ι L)
    (fun k x => coeff (v j) k * Y.pushed (freq k) i j x)
    (fun k _ => continuous_const.mul (Y.pushed_cont (freq k) i j))]
  exact Finset.sum_congr rfl fun _ _ => coeff_mul _ _ _

end Lift
end HaefligerThurston.Prefix.Phase
