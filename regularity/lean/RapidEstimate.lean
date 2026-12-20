import RapidForward
import RapidRecipe

/-! A finite commutator recipe on a ball from the estimates 17 and 8.
No continuity of the choice function is needed. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Assembly
open HaefligerThurston.Summation
open Filter Metric Real

lemma rapid_root {I : Type} {w a : I → ℝ} (h : Rates.Rapid w a) (h₀ : ∀ i, 0 ≤ a i)
    {n : ℕ} (hn : n ≠ 0) :
    Rates.Rapid w (fun i => (a i) ^ ((n:ℝ)⁻¹)) := by
  intro M hm
  have hp : 0 < (n:ℝ) := by positivity
  obtain ⟨c,hc,b⟩ := h (n*M) (by positivity)
  refine ⟨c ^ ((n:ℝ)⁻¹),by positivity,fun i => ?_⟩
  have e := rpow_le_rpow (h₀ i) (b i) (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rw [Real.mul_rpow hc (exp_pos _).le,←Real.exp_mul,
    show -(n*M) * w i * (n:ℝ)⁻¹ = -M * w i by field_simp] at e
  exact e

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

def root (g : Diff E) (s : ℕ) := (gauge g s)^(((20:ℕ):ℝ)⁻¹)
lemma root_nn (g : Diff E) (s : ℕ) : 0 ≤ root g s := rpow_nonneg (gauge_nn _ _) _
lemma root_pos {g : Diff E} (h : g ≠ 1) (s : ℕ) : 0 < root g s :=
  rpow_pos_of_pos (gauge_pos _ h) _
lemma root_power (g : Diff E) (s : ℕ) : (root g s)^20 = gauge g s :=
  rpow_inv_natCast_pow (gauge_nn _ _) (by decide)
lemma root_rapid {u : ℕ → Diff E} (h : Sequences u) (s : ℕ) :
    Rates.Rapid wt (fun i => root (u i) s) :=
  rapid_root (gauge_sub.mp h.1.1 s) (fun _ => gauge_nn _ _) (by decide : 20 ≠ (0:ℕ))

/-- Single-element version of the commutator estimate. The fixed order
shift allowed in the last factor accommodates conversion of Sobolev
estimates to sup norms. The entrywise estimates hold for the same list. -/
structure Estimate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (b J : ℕ) where
  s : ℕ
  outer : ℝ
  c : ℝ
  star : ℝ
  index : ℕ → ℕ
  cut : ℕ → ℝ
  C : ℕ → ℝ
  positive : 0 < c ∧ 0 < star ∧ ∀ n, 0 < cut n ∧ 0 < C n
  factor : ∀ (g : Diff E), Inside g.val b → ∀ d : ℝ, 0 < d → d ≤ star →
    gauge g s ≤ c*d^17 → ∃ w : Word (Diff E), w.length ≤ J ∧ val w = g ∧
      ∀ t ∈ w, Inside t.1.val outer ∧ Inside t.2.val outer ∧
        ∀ n, d ≤ cut n → gauge t.1 n ≤ C n * d ∧
          gauge t.2 n ≤ C n * gauge g (index n) / d^8

variable {b J : ℕ}
namespace Estimate
variable (P : Estimate E b J)
def eligible (g : Diff E) :=
  Inside g.val b ∧ g ≠ 1 ∧ root g P.s ≤ P.star ∧ gauge g P.s ≤ P.c*(root g P.s)^17

def list (g : Diff E) : Word (Diff E) := by
  classical
  exact if h : P.eligible g then
    (P.factor g h.1 _ (root_pos h.2.1 _) h.2.2.1 h.2.2.2).choose else []

lemma specification (g : Diff E) (h : P.eligible g) :
    (P.list g).length ≤ J ∧ val (P.list g) = g ∧
    ∀ t ∈ P.list g, Inside t.1.val P.outer ∧ Inside t.2.val P.outer ∧
      ∀ n, root g P.s ≤ P.cut n → gauge t.1 n ≤ P.C n * root g P.s ∧
        gauge t.2 n ≤ P.C n * gauge g (P.index n) / (root g P.s)^8 := by
  rw [list,dite_eq_left h]
  exact (P.factor g h.1 _ (root_pos h.2.1 _) h.2.2.1 h.2.2.2).choose_spec

lemma empty {g : Diff E} (h : ¬P.eligible g) : P.list g = [] := by simp [list,h]

lemma width (g : Diff E) : (P.list g).length ≤ J := by
  by_cases h : P.eligible g
  · exact (P.specification _ h).1
  · rw [P.empty h];simp

lemma valid {u : ℕ → Diff E} (h : Sequences u) :
    ∀ᶠ i in atTop, Inside (u i).val b → val (P.list (u i)) = u i := by
  have r := root_rapid h P.s
  filter_upwards [rate_eventual r P.positive.1,rate_eventual r P.positive.2.1,
    rate_eventual r zero_lt_one] with i hc hs hu
  intro hi
  by_cases hi' : u i = 1
  · rw [P.empty (fun e => e.2.1 hi'), hi'];rfl
  have le : gauge (u i) P.s ≤ P.c * root (u i) P.s^17 := by
    rw [←root_power]
    exact (pow_le_pow_of_le_one (root_nn _ _) hu (by decide : 17+1 ≤ 20)).trans
      (by rw [pow_succ'];exact mul_le_mul_of_nonneg_right hc (pow_nonneg (root_nn _ _) _))
  exact (P.specification _ ⟨hi,hi',hs,le⟩).2.1

end Estimate
end HaefligerThurston.Rapid
