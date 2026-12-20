import RowRateInitial
import TameSobolev

/-!
# Initial Sobolev heights in the actual Euclidean rows

Every fixed high order is uniformly bounded before the iteration.
At the finite starting order the inverse-power inequality can be
imposed uniformly while making the seed arbitrarily small.
-/

noncomputable section
namespace HaefligerThurston.RowRate
open HaefligerThurston.Summation HaefligerThurston.Assembly HaefligerThurston.Rapid
open Filter Real
variable {u : ℕ → ℝ} {C c : ℝ} {n : ℕ}

open MeasureTheory HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Factor.Coordinates HaefligerThurston.Tame

variable {I : Type} [Fintype I] [DecidableEq I] (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
    {m s : ℕ} {q : Rapid.Initial (Space I) m}

omit [DecidableEq I] in
lemma in_ball {g : Diff (Space I)} (h : Inside g.val 1) : inBall g := by
  intro x hx
  exact h x (by linarith)

theorem Start.sob_uniform (d : Start q c s n) (r : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ν,
      RowIn (fun g => 1 + sob μ r g ≤ K) (d.rows ν) := by
  obtain ⟨A,hA,e⟩ := sob_of_gauge μ r
  obtain ⟨D,hD,v⟩ := rate_bounded wt_nn (major_rapid q r)
  have ha := zero_le_one.trans hA
  refine ⟨1+A*D, le_add_of_nonneg_right (by positivity), ?_⟩
  intro ν p hp
  have h (g) (hg : Inside (g : Diff (Space I)).val 1 ∧ Rapid.gauge g r ≤ major q r ν) :
      1+sob μ r g ≤ 1+A*D :=
    add_le_add le_rfl ((e g (in_ball hg.1)).trans
      (mul_le_mul_of_nonneg_left (hg.2.trans (v ν)) ha))
  exact ⟨h _ (d.all r ν p hp).1,h _ (d.all r ν p hp).2⟩

theorem start_sobolev (q : Rapid.Initial (Space I) m) (s : ℕ)
    (hc : 0 < c) (hn : n ≠ 0) :
    ∃ (u : ℕ → ℝ) (v : ℕ → Word (Diff (Space I))),
      Seed u ∧ (∀ ν, u ν ≤ c) ∧ Rows.InitialRows q v ∧
      (∀ ν, RowIn (fun g => Inside g.val 1 ∧ Rapid.gauge g s ≤ u ν ^ n) (v ν)) ∧
      (∀ r : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ ν, RowIn (fun g => 1 + sob μ r g ≤ K) (v ν)) ∧
      (∀ B : ℕ, 1 ≤ B → ∀ ν, RowIn (fun g => 1 + sob μ s g ≤ (u ν)⁻¹^B) (v ν)) := by
  obtain ⟨A,hA,e⟩ := sob_of_gauge μ s
  let b := min c (1+A)⁻¹
  have hA' := zero_le_one.trans hA
  have hb : 0 < b := lt_min hc (by positivity)
  obtain ⟨d⟩ := prepare q s hb hn
  exact ⟨d.seed,d.rows,d.valid,fun ν => (d.cap ν).trans (min_le_left ..),d.initial,
    d.small,d.sob_uniform μ,by
      intro B hB ν p hp
      have h (g) (hg : Inside (g : Diff (Space I)).val 1 ∧ Rapid.gauge g s ≤ d.seed ν ^ n) :
          1+sob μ s g ≤ (d.seed ν)⁻¹^B := by
        have h₁ := d.valid.pos ν
        have h₂ := (d.valid.lt ν).le
        have hl : Rapid.gauge g s ≤ 1 :=
          hg.2.trans (pow_le_one₀ h₁.le h₂)
        have he : d.seed ν ≤ (1+A)⁻¹ := (d.cap ν).trans (min_le_right ..)
        have hv : 1+A ≤ (d.seed ν)⁻¹ := by simpa using inv_anti₀ h₁ he
        exact (add_le_add le_rfl ((e _ (in_ball hg.1)).trans (mul_le_of_le_one_right hA' hl))).trans
          (hv.trans (le_self_pow₀ ((one_le_inv₀ h₁).mpr h₂) (by omega : B ≠ 0)))
      exact ⟨h _ (d.small ν p hp).1,h _ (d.small ν p hp).2⟩⟩

end HaefligerThurston.RowRate
