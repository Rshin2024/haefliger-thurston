import FourierTowerSigned
/-!
# Prescribed log levels for simultaneous towers

The levels are integral, grow geometrically along each tower and
start at the prescribed outer scale on all sufficiently late rows.
The motion estimates hold on a witness strictly between each level
and its corresponding Fourier time.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Assembly.Rates AffinePlot.Sheets
open scoped Topology ContDiff

variable {J : Type} {p : Bootstrap.Parameters} {f : Family J p}

def expense (f : Family J p) (q : Row J) :=
  log (2+f.T q) + f.width q + log (f.H q:ℝ)

structure Levels (f : Family J p) where
  ρ : Row J → ℕ
  pos : ∀ q, 0 < ρ q
  lower : ∀ q, (p.κ/4)*(ρ q:ℝ) ≤ ρ (succ q)
  upper : ∀ q, (ρ (succ q):ℝ) ≤ 4*p.κ*(ρ q:ℝ)
  gap : Tendsto (fun q => (ρ q:ℝ)/f.T q) cofinite (𝓝 0)
  small : Tendsto (fun q => expense f q/(ρ q:ℝ)) cofinite (𝓝 0)

lemma expense_log (f : Family J p) (q : Row J) : log (2+f.T q) ≤ expense f q :=
  (le_add_of_nonneg_right ((f.X q.1).wnn _)).trans
    (le_add_of_nonneg_right ((f.X q.1).h_nn _))

lemma of_ratio {A B : Row J → ℝ} (hB : ∀ q, 0<B q)
    (h : Tendsto (fun q => A q/B q) cofinite (𝓝 0)) : Dominates B A := by
  intro M hm
  filter_upwards [h.eventually_le_const (inv_pos.mpr hm)] with q he
  exact (le_inv_mul_iff₀ hm).mp ((div_le_iff₀ (hB q)).mp he)

namespace Levels
variable (d : Levels f)

lemma positive (q : Row J) : (0:ℝ)<d.ρ q := Nat.cast_pos.mpr (d.pos _)
lemma dominated : Dominates f.T (fun q => (d.ρ q:ℝ)) := of_ratio f.pos d.gap
lemma dominates : Dominates (fun q => (d.ρ q:ℝ)) (expense f) := of_ratio d.positive d.small

lemma proper : Assembly.Rates.Proper (fun q => (d.ρ q:ℝ)) := by
  intro t
  have he := eventually_cofinite.mp d.dominates.eventually_le
  apply (he.union (f.clock.properT (exp t))).subset
  intro q hq
  change (d.ρ q:ℝ) ≤ t at hq
  by_cases h : expense f q ≤ d.ρ q
  · right
    change f.clock.T q ≤ _
    rw [←f.time]
    have hl := (log_le_iff_le_exp (by linarith [f.pos q] : 0 < 2+f.T q)).mp
      ((expense_log f q).trans (h.trans hq))
    linarith
  exact Or.inl h

def weight : ThinArray.Weight (Row J) := ⟨fun q => d.ρ q,d.positive,d.proper⟩

def witness : ThinArray.Witness d.weight where
  val := mid d.weight.val f.T
  nonneg q := (d.positive q).le.trans (mid_ge d.weight.val f.T q)
  faster := (midway d.dominated (fun q => (d.positive q).le) (fun q => (f.pos q).le)).1

lemma witness_gap : Dominates f.T d.witness.val :=
  (midway d.dominated (fun q => (d.positive q).le) (fun q => (f.pos q).le)).2

end Levels

theorem simultaneous {f : Family ℕ p} {δ : ℕ → ℝ} {q b : ℕ → ℕ}
    (schedule : Bootstrap.Schedule f.X δ q) (hk : 4<p.κ)
    (hδ : Tendsto δ atTop atTop) (hb : ∀ ν, 0<b ν)
    (he : ∀ ν, (b ν:ℝ)*δ ν = (f.X ν).T 0) :
    ∃ d : Levels f, ∀ᶠ ν in atTop, d.ρ (start ν) = b ν := by
  obtain ⟨ρ,h₀,hl,hg,hs⟩ := Bootstrap.simultaneous_levels schedule f.localStep hk hδ hb he
  exact ⟨⟨fun p => ρ p.1 p.2,fun p => (hl _ _).1,
    fun p => (hl p.1 p.2).2.1,fun p => (hl p.1 p.2).2.2,hg,hs⟩,h₀⟩

end HaefligerThurston.Fourier.Tower
