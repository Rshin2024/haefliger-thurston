import FourierHigh
/-!
# Recovering spatial accuracy from a more precise band approximation

Suppose a periodic difference is bounded by τB in order zero and has
a finite-band approximant with error τ^(r+1)D. A high bound A through
order r+1 is enough to retain a full factor τ through order r. For r=1
the preliminary approximation needs precisely double accuracy.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Upgrade
open Smooth Prefix Prefix.Torus AffinePlot.Sheets
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ L A B D : ℝ} {r : ℕ}
  {u v : Torus.Field ι}

omit [DecidableEq ι] in
lemma sub_regular (hu : Regular u) (hv : Regular v) : Regular (u-v) :=
  ⟨hu.smooth.sub hv.smooth,fun a x => congrArg₂ (· - ·) (hu.per a x) (hv.per a x)⟩

omit [DecidableEq ι] in
lemma sub_size (hu : Regular u) (hv : Regular v) (a : Rapid.Size u r A) (b : Rapid.Size v r B) :
    Rapid.Size (u-v) r (A+B) := by
  intro x i hi
  rw [iteratedFDeriv_sub_apply (hu.smooth.of_le (by simp)).contDiffAt
    (hv.smooth.of_le (by simp)).contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (a x i hi) (b x i hi))

def factor (ι : Type) [Fintype ι] (L : ℝ) (r : ℕ) :=
  number ι L * (1+Prefix.Torus.slope ι L)^(r+1)

def price (ι : Type) [Fintype ι] (r : ℕ) (L A B D : ℝ) :=
  let E := factor ι L r * (B+D)
  (2*8^(r+1))^r * (D + (A+E)) + E

lemma band (hl : 1≤L) (hu : Cube L u) (a : Small A u) (r : ℕ) :
    Rapid.Size u (r+1) (factor ι L r*A) := by
  have hn : 0 ≤ number ι L := by unfold number;positivity
  have hs : 0 ≤ Prefix.Torus.slope ι L := by unfold Prefix.Torus.slope;positivity
  intro x i hi
  apply (hu.high hl a.nn (modes_bound a) x i).trans
  rw [factor,mul_comm A,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ a.nn
  apply mul_le_mul_of_nonneg_left _ hn
  exact (pow_le_pow_left₀ hs (le_add_of_nonneg_left zero_le_one) i).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right hs) hi)

omit [DecidableEq ι] in
lemma residual (ht : 0<τ) (hu : τ≤1) (h : Regular u)
    (a : Rapid.Size u (r+1) A) (b : Small (τ^(r+1)*D) u) :
    Rapid.Size u r (τ*((2*8^(r+1))^r*(D+A))) := by
  have he := Tame.bounded_periodic h.smooth h.per
  have ha := a.nonneg
  have h₀ : Rapid.jet u 0 ≤ τ^(r+1)*D := by
    apply Rapid.Size.jet_le
    intro x i hi
    rw [show i=0 by omega,norm_iteratedFDeriv_zero]
    exact b x
  intro x i hi
  have e := Rapid.interpolate he h.smooth (show i ≤ r+1 by omega) ht
  apply le_of_mul_le_mul_right _ (pow_pos ht r)
  apply (mul_le_mul (he.le i x) (pow_le_pow_of_le_one ht.le hu hi) (by positivity)
    (he.nn _)).trans
  apply e.trans
  have hx := add_le_add h₀ (mul_le_mul_of_nonneg_right a.jet_le (pow_nonneg ht.le (r+1)))
  have h₂ : (1:ℝ) ≤ 2*8^(r+1) := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  apply (mul_le_mul (pow_le_pow_right₀ h₂ hi) hx
    (add_nonneg (he.nn _) (mul_nonneg (he.nn _) (by positivity))) (by positivity)).trans
  rw [pow_succ τ]
  exact le_of_eq (by ring)

theorem sharpen (ht : 0<τ) (hu : τ≤1) (hl : 1≤L) (hd : 0≤D)
    (h : Regular u) (a : Rapid.Size u (r+1) A) (b : Small (τ*B) u)
    (hv : Cube L v) (e : Near (τ^(r+1)*D) u v) :
    Rapid.Size u r (τ*price ι r L A B D) := by
  let E := factor ι L r * (B+D)
  have hτ : τ^(r+1)*D ≤ τ*D :=
    mul_le_mul_of_nonneg_right (pow_le_of_le_one ht.le hu (by omega)) hd
  have he : Small (τ*(B+D)) v := by
    intro x
    rw [mul_add,add_comm]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add ((e.symm x).trans hτ) (b x))
  have hc : Rapid.Size v (r+1) (τ*E) :=
    (band hl hv he r).mono le_rfl (le_of_eq (by unfold E;ring))
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_right hc.nonneg ht
  have hc' := hc.mono le_rfl (mul_le_of_le_one_left hE hu)
  have hw := sub_regular h hv.toRegular
  have hm := residual ht hu hw (sub_size h hv.toRegular a hc') e.small
  intro x
  have hz := Rapid.At.add hw.smooth hv.smooth (hm x) ((hc x).mono (Nat.le_succ _) le_rfl)
  rw [sub_add_cancel] at hz
  exact hz.mono le_rfl (le_of_eq (by unfold price E;ring))

end HaefligerThurston.Fourier.Upgrade
