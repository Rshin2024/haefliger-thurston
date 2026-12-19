import RowRateSobolev

/-!
# Sobolev heights on actual finite principal rows

The empty row has height one. A nonempty row has height one plus the
largest Sobolev displacement of either argument. The pointwise lemmas
avoid any choice of a maximizing index in the iteration.
-/

noncomputable section
namespace HaefligerThurston.RowRate
open HaefligerThurston.Summation HaefligerThurston.Assembly HaefligerThurston.Rapid
open Filter Real
variable {u : ℕ → ℝ} {C c : ℝ} {n : ℕ}

open HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Factor.Coordinates HaefligerThurston.Tame
open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I] (μ : Measure (Space I))

def height (r : ℕ) : Word (Diff (Space I)) → ℝ
  | [] => 1
  | (g,h)::l => max (max (1+sob μ r g) (1+sob μ r h)) (height r l)

lemma one_le_height (r : ℕ) (l : Word (Diff (Space I))) : 1 ≤ height μ r l := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    obtain ⟨g,h⟩ := p
    exact ih.trans (le_max_right ..)

lemma height_pos (r : ℕ) (l : Word (Diff (Space I))) : 0 < height μ r l :=
  zero_lt_one.trans_le (one_le_height ..)

lemma height_le {r : ℕ} {l : Word (Diff (Space I))} {A : ℝ} (ha : 1 ≤ A)
    (h : RowIn (fun g => 1 + sob μ r g ≤ A) l) : height μ r l ≤ A := by
  induction l with
  | nil => exact ha
  | cons p l ih =>
    obtain ⟨g,k⟩ := p
    have a := h _ (List.mem_cons_self ..)
    exact max_le (max_le a.1 a.2) (ih (fun _ hz => h _ (List.mem_cons_of_mem _ hz)))

lemma row_le_height (r : ℕ) (l : Word (Diff (Space I))) :
    RowIn (fun g => 1 + sob μ r g ≤ height μ r l) l := by
  induction l with
  | nil => exact fun p hp => False.elim (List.not_mem_nil hp)
  | cons p l ih =>
    obtain ⟨g,h⟩ := p
    rw [height]
    intro q hq
    rcases List.mem_cons.mp hq with he|he
    · subst q
      exact ⟨(le_max_left ..).trans (le_max_left ..),(le_max_right ..).trans (le_max_left ..)⟩
    exact ⟨(ih _ he).1.trans (le_max_right ..),(ih _ he).2.trans (le_max_right ..)⟩

lemma height_of_sob {r : ℕ} {l : Word (Diff (Space I))} {A : ℝ} (ha : 0 ≤ A)
    (h : RowIn (fun g => sob μ r g ≤ A) l) : height μ r l ≤ 1+A :=
  height_le μ (le_add_of_nonneg_right ha)
    (fun _ hp => ⟨add_le_add le_rfl (h _ hp).1, add_le_add le_rfl (h _ hp).2⟩)

lemma row_sob (r : ℕ) (l : Word (Diff (Space I))) :
    RowIn (fun g => sob μ r g ≤ height μ r l) l :=
  fun _ hp => ⟨(le_add_of_nonneg_left zero_le_one).trans (row_le_height μ r l _ hp).1,
    (le_add_of_nonneg_left zero_le_one).trans (row_le_height μ r l _ hp).2⟩

theorem initial_height [μ.IsAddHaarMeasure] {m : ℕ} (q : Rapid.Initial (Space I) m)
    (s : ℕ) (hc : 0 < c) (hn : n ≠ 0) :
    ∃ (u : ℕ → ℝ) (v : ℕ → Word (Diff (Space I))),
      Seed u ∧ (∀ ν, u ν ≤ c) ∧ Rows.InitialRows q v ∧
      (∀ ν, RowIn (fun g => Inside g.val 1 ∧ Rapid.gauge g s ≤ u ν ^ n) (v ν)) ∧
      (∀ r : ℕ, ∃ K : ℝ, ∀ ν, height μ r (v ν) ≤ K) ∧
      (∀ B : ℕ, 1 ≤ B → ∀ ν, height μ s (v ν) ≤ (u ν)⁻¹^B) := by
  obtain ⟨a,v,ha,b,hv,h₀,h₁,h₂⟩ := start_sobolev μ q s hc hn
  refine ⟨a,v,ha,b,hv,h₀,?_,?_⟩
  · intro r
    obtain ⟨K,hK,e⟩ := h₁ r
    exact ⟨K,fun i => height_le μ hK (e i)⟩
  · intro B hB ν
    exact height_le μ (one_le_pow₀ ((one_le_inv₀ (ha.pos ν)).mpr (ha.lt ν).le)) (h₂ B hB ν)

end HaefligerThurston.RowRate
