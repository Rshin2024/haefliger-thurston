import PrefixFourierCharacter
/-!
# A C^s remainder theorem for an actual finite Fourier multiplier

The transition between radii L and 2L can be smooth, sharp or anisotropic.
No differentiability assumption on the multiplier is needed for this tail.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Smooth
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L C : ℝ} {d s r : ℕ}

def coeff (f : Space ι → ℂ) (m : ι → ℤ) :=
  Lift.coefficient volume (standard ι) (freq m) f

structure Cutoff (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℝ) where
  χ : (ι → ℤ) → ℂ
  core : ∀ m, ‖freq m‖ ≤ L → χ m = 1
  outer : ∀ m, m ∉ box ι (2*L) → χ m = 0
  bound : ∀ m, ‖1-χ m‖ ≤ 1

namespace Cutoff
variable (P : Cutoff ι L) {f : Space ι → ℂ}

def truncate (f : Space ι → ℂ) (x : Space ι) :=
  ∑ m ∈ box ι (2*L), (P.χ m * coeff f m) * char (freq m) x

def loss (f : Space ι → ℂ) (m : ι → ℤ) (x : Space ι) :=
  ((1-P.χ m)*coeff f m) * char (freq m) x

lemma loss_smooth (f : Space ι → ℂ) (m : ι → ℤ) : ContDiff ℝ ∞ (P.loss f m) :=
  contDiff_const.mul (char_smooth _)

lemma residual (hf : Continuous f) (hp : Periodic (standard ι) f)
    (h : Summable (fun n => (1-P.χ n)*coeff f n)) :
    (f-P.truncate f) = fun x => ∑' m, P.loss f m x := by
  have hz (m) (hm : m ∉ box ι (2*L)) : P.χ m * coeff f m = 0 := by
    rw [P.outer m hm,zero_mul]
  have he : Summable (coeff f) := (h.add (summable_of_ne_finset_zero hz)).congr
    (fun n => by rw [sub_mul, one_mul, sub_add_cancel])
  funext x
  have hx := sum_lift hf hp he x
  have hs : HasSum (fun n => (P.χ n * coeff f n) * char (freq n) x) (P.truncate f x) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by rw [hz n hn,zero_mul]
  exact ((hx.sub hs).congr_fun (g:=fun n => P.loss f n x) (fun n => by
    rw [loss,sub_mul,one_mul,sub_mul];rfl)).tsum_eq.symm

lemma loss_bound (hL : 1 ≤ L) (hs : s ≤ d)
    (he : ∀ m, L < ‖freq m‖ → |2*Real.pi*‖freq m‖|^d * ‖coeff f m‖ ≤ C)
    (hr : r ≤ s) (m : ι → ℤ) (x : Space ι) :
    ‖iteratedFDeriv ℝ r (P.loss f m) x‖ ≤ C * tail L (d-s) m := by
  apply (term_bound (freq m) x r ((1-P.χ m)*coeff f m)).trans
  by_cases hm : L < ‖freq m‖
  · rw [tail,ite_eq_left hm,norm_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (P.bound m))
      (by positivity)).trans (ratio hs hr (hL.trans hm.le) (norm_nonneg _) (he m hm))
  · rw [P.core m (le_of_not_gt hm),sub_self,zero_mul,norm_zero,zero_mul,
      tail,ite_eq_right hm,mul_zero]

theorem estimate (hf : Continuous f) (hp : Periodic (standard ι) f)
    (hL : 1 ≤ L) (hs : s+Fintype.card ι < d) (hc : 0 ≤ C)
    (he : ∀ m, L < ‖freq m‖ → |2*Real.pi*‖freq m‖|^d * ‖coeff f m‖ ≤ C)
    (x : Space ι) (r : ℕ) (hr : r ≤ s) :
    ‖iteratedFDeriv ℝ r (f-P.truncate f) x‖ ≤
      C * (2 * 6^Fintype.card ι * L⁻¹^(d-s-Fintype.card ι)) := by
  have hd : s ≤ d := by omega
  obtain ⟨hu,hv⟩ := tail_total (ι:=ι) hL (show Fintype.card ι < d-s by omega)
  let v := fun (_ : ℕ) (m : ι → ℤ) => C * tail L (d-s) m
  have hsum (j : ℕ) : Summable (v j) := hu.mul_left _
  have h₀ : Summable (fun n => (1-P.χ n)*coeff f n) := by
    apply (hsum 0).of_norm_bounded
    intro n
    have e := P.loss_bound hL hd he (Nat.zero_le _) n x
    rwa [norm_iteratedFDeriv_zero,loss,norm_mul,char_norm,mul_one] at e
  have hb (k : ℕ) (m : ι → ℤ) (y : Space ι) (hk : (k:ℕ∞) ≤ s) :
      ‖iteratedFDeriv ℝ k (P.loss f m) y‖ ≤ v k m :=
    P.loss_bound hL hd he (by exact_mod_cast hk) m y
  have hsm (m) : ContDiff ℝ (↑(s:ℕ∞)) (P.loss f m) :=
    (P.loss_smooth _ _).of_le (by simp)
  rw [P.residual hf hp h₀,iteratedFDeriv_tsum_apply hsm (fun k _ => hsum k) hb
    (show (r:ℕ∞) ≤ s by exact_mod_cast hr)]
  have eh (m) := P.loss_bound hL hd he hr m x
  have hl := (hsum r).of_nonneg_of_le (fun _ => norm_nonneg _) eh
  apply (norm_tsum_le_tsum_norm hl).trans
  apply (hl.tsum_le_tsum eh (hsum r)).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hv hc

end Cutoff
end HaefligerThurston.Prefix.Phase
