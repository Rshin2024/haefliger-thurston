import FiniteDirect.RapidInterpolation
import FiniteDirect.RapidLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A concrete finite-order size function on genuine diffeomorphisms
and a consequence of interpolation freezing the exponent at 10. -/
noncomputable section
namespace FiniteOrderTools.Rapid
open FiniteOrderTools.Assembly Filter Real
open scoped ContDiff
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

def gauge (g : Diff E) (n : ℕ) := ⨆ i : Fin (n+1), jet (move g) i.val

omit [ProperSpace E] in
lemma gauge_le {g : Diff E} {n : ℕ} {c : ℝ} (h : Size (move g) n c) : gauge g n ≤ c :=
  ciSup_le fun i => (h.mono (Nat.le_of_lt_succ i.isLt) le_rfl).jet_le

lemma gauge_size (g : Diff E) (n : ℕ) : Size (move g) n (gauge g n) := by
  have b : BoundedJets (move g) := bounded g
  intro p i hi
  apply (b.le i p).trans
  let k : Fin (n+1) := ⟨i,by omega⟩
  exact le_ciSup (f:=fun j : Fin (n+1) => jet (move g) j.val)
    (Set.finite_range _).bddAbove k

lemma gauge_nn (g : Diff E) (n : ℕ) : 0 ≤ gauge g n := (gauge_size g n).nonneg

lemma gauge_pos {g : Diff E} (n : ℕ) (h : g ≠ 1) : 0 < gauge g n := by
  by_contra! he
  apply h
  apply Subtype.ext
  apply Equiv.ext
  intro p
  exact sub_eq_zero.mp (norm_eq_zero.mp ((((gauge_size g n) p).value.trans he).antisymm (norm_nonneg _)))

lemma gauge_mono (g : Diff E) : Monotone (gauge g) :=
  fun _ _ h => gauge_le ((gauge_size g _).mono h le_rfl)

lemma gauge_one (n : ℕ) : gauge (1:Diff E) n = 0 :=
  (gauge_le (Size.one n)).antisymm (gauge_nn _ _)

lemma gauge_sub {w : I → ℝ} {x : I → Diff E} :
    Decays w x ↔ ∀ n, Rates.Rapid w (fun i => gauge (x i) n) := by
  constructor
  · intro h n
    obtain ⟨a,ha,hx⟩ := h n
    exact ha.smaller (fun i => gauge_le (hx i))
  · exact fun h n => ⟨_,h n,fun i => gauge_size _ _⟩

def divider (n : ℕ) : ℝ := (2 * 8^(2*(n+1)))^n * 2
lemma divider_pos (n : ℕ) : 0 < divider n := by unfold divider;positivity

theorem gauge_interpolate (g : Diff E) (n : ℕ) {d : ℝ} (hd : 0 < d) (hu : d ≤ 1)
    (low : gauge g 0 ≤ d^20) (high : gauge g (2*(n+1)) ≤ 1) :
    gauge g n ≤ divider n * d^10 := by
  have b : BoundedJets (move g) := bounded g
  let t := (d^10 : ℝ) ^ (((n+1:ℕ):ℝ)⁻¹)
  have ht : 0 < t := rpow_pos_of_pos (by positivity) _
  have eq : t^(n+1) = d^10 := rpow_inv_natCast_pow (by positivity) (by omega)
  have hu' : t ≤ 1 := rpow_le_one (by positivity) (pow_le_one₀ hd.le hu) (by positivity)
  have e : t^(2*(n+1)) = d^20 := by rw [Nat.mul_comm 2,pow_mul,eq,←pow_mul]
  have l := (gauge_size g 0).jet_le.trans low
  have p := (gauge_size g _).jet_le.trans high
  apply gauge_le
  intro x k hk
  apply (b.le _ _).trans
  apply le_of_mul_le_mul_right _ (show 0 < d^10 by positivity)
  have he := interpolate b (smooth_move g) (show k ≤ 2*(n+1) by omega) ht
  rw [e] at he
  have c : jet (move g) 0 + jet (move g) (2*(n+1))*d^20 ≤ 2*d^20 := by
    linarith [mul_le_mul_of_nonneg_right p (show 0 ≤ d^20 by positivity)]
  calc
    _ ≤ jet (move g) k * t^k := mul_le_mul_of_nonneg_left
      (eq ▸ pow_le_pow_of_le_one ht.le hu' (show k ≤ n+1 by omega)) (b.nn _)
    _ ≤ _ := he
    _ ≤ (2 * 8^(2*(n+1)))^n * (2 * d^20) := by
      apply mul_le_mul _ c (add_nonneg (b.nn _) (mul_nonneg (b.nn _) (by positivity))) (by positivity)
      exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
        (by norm_num) (one_le_pow₀ (by norm_num))) hk
    _ = _ := by unfold divider;ring

end FiniteOrderTools.Rapid
