import FiniteDirect.RapidModerate
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The logarithmic weight, polynomial decay and finite exceptions. -/
noncomputable section
namespace FiniteOrderTools.Rapid
open FiniteOrderTools.Assembly Filter Metric Real Topology

def wt (n : ℕ) := log ((n:ℝ) + 1)
lemma wt_nn (n : ℕ) : 0 ≤ wt n := log_nonneg (by simp)
lemma wt_mono : Monotone wt := by
  intro m n h
  exact log_le_log (by positivity) (by gcongr)
lemma wt_top : Tendsto wt atTop atTop := by
  exact tendsto_log_atTop.comp (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

def tol (m : ℕ) := exp (-((m:ℝ)+1)*wt m)
lemma tol_pos (m : ℕ) : 0 < tol m := exp_pos _

lemma tol_rapid : Rates.Rapid wt tol := by
  intro M hM
  obtain ⟨l,hl⟩ := exists_nat_ge M
  apply Rates.eventual zero_le_one
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop l] with i hi
  rw [one_mul,tol,exp_le_exp]
  have e : (l:ℝ) ≤ i := by exact_mod_cast hi
  exact mul_le_mul_of_nonneg_right (by linarith) (wt_nn i)

lemma rate_eventual {a : ℕ → ℝ} (h : Rates.Rapid wt a) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in atTop, a i ≤ e := by
  obtain ⟨c,hc,hb⟩ := h 1 zero_lt_one
  have hh : Tendsto (fun i => c * exp (-wt i)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp wt_top).const_mul c
  filter_upwards [hh.eventually_le_const he] with i hi
  exact (hb i).trans (by simpa using hi)

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : I → ℝ} {x y : I → Diff E}

lemma Decays.eventual {u : ℕ → Diff E} (h : Decays wt u) (m : ℕ) :
    ∀ᶠ i in atTop, Size (move (u i)) m (tol m) := by
  obtain ⟨a,ha,hx⟩ := h m
  filter_upwards [rate_eventual ha (tol_pos m)] with i hi
  exact (hx i).mono le_rfl hi

variable [ProperSpace E]

lemma decays_of_eventual
    (h : ∀ n, ∃ a : I → ℝ, Rates.Rapid w a ∧
      ∀ᶠ i in cofinite, Size (move (x i)) n (a i)) : Decays w x := by
  classical
  intro n
  obtain ⟨a,ha,hx⟩ := h n
  choose b hb using fun i => bounded (x i) n
  let z (i : I) := if Size (move (x i)) n (a i) then a i else b i
  refine ⟨z,?_,fun i => ?_⟩
  · intro M hm
    obtain ⟨C,hc,g⟩ := ha M hm
    apply Rates.eventual hc
    filter_upwards [hx] with i hi
    simpa [z,hi] using g i
  · unfold z
    split
    · assumption
    · exact hb _

lemma Decays.congr (h : Decays w x) (e : x =ᶠ[cofinite] y) : Decays w y := by
  apply decays_of_eventual
  intro n
  obtain ⟨a,ha,hx⟩ := h n
  refine ⟨a,ha,?_⟩
  filter_upwards [e] with i hi
  rw [←hi]
  exact hx _

lemma Both.congr (h : Both w x) (e : x =ᶠ[cofinite] y) : Both w y :=
  ⟨h.1.congr e,h.2.congr (e.mono (fun _ h => congrArg Inv.inv h))⟩

lemma diagonal {u : ℕ → Diff E} (h : ∀ i, Size (move (u i)) i (tol i)) : Decays wt u := by
  apply decays_of_eventual
  intro n
  refine ⟨tol,tol_rapid,?_⟩
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop n] with i hi
  exact (h i).mono hi le_rfl

end FiniteOrderTools.Rapid
