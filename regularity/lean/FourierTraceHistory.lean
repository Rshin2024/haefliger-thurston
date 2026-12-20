import FourierSeedTower
/-!
# Reading every old actor as a word in the earlier elementary motions
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired Wall.Tuples.Tensor
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
  {a : Bootstrap.Seed t (Round.Frame ι)} {i j r : ℕ} {g : Lifts ι}

namespace Round.Plan.Run
variable (v : Q.Run a)

def data (i : ℕ) := (v.stage i).payload
def presentation (i : ℕ) := (v.selected i).choose
def step (i : ℕ) := (v.selected i).choose_spec.choose
def born (i : ℕ) := Age.motions (v.step i).permit.guard.scale Q.D

lemma step_eq (i : ℕ) : (v.step i).stage = v.stage (i+1) := (v.selected i).choose_spec.choose_spec

lemma first : v.tower.T 0 = a.T₀ := by
  change t.κ^0 * a.T₀ = _
  rw [pow_zero,one_mul]

lemma bounds_new (h : g∈v.born i) :
    torusGauge g 1 ≤ exp (-v.tower.T i/3) ∧
    ∀ r, t.r₀≤r → torusGauge g r ≤ v.tower.upper i r := by
  obtain ⟨e,d⟩ := Age.active_motions (v.step i).output g h
  exact ⟨e,fun r hr => (d r hr).trans_eq ((a.sameAt v.stage v.start i).upper r).symm⟩

lemma record (i : ℕ) :
    (v.data (i+1)).history = Age.updated (v.data i).history i (v.born i) := by
  unfold data
  rw [←v.step_eq i]
  change Age.updated _ _ _ = _
  rw [(v.live i).age];rfl

lemma history (h : g∈(v.data i).history j) : g∈v.born j := by
  induction i with
  | zero =>
    have e := ((v.live 0).past j g h).1
    rw [(v.live 0).age] at e;omega
  | succ i ih =>
    rw [v.record,Age.updated] at h
    split at h
    · rename_i e;subst j;exact h
    · exact ih h

lemma small (h : g∈(v.data i).small) :
    torusGauge g 1 ≤ exp (-v.tower.T i/3) := by
  apply ((v.live i).small g h).trans
  change exp (-Q.α*v.tower.T i) ≤ _
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right Q.order (v.tower.time_pos i).le,v.tower.time_pos i]

lemma high (hc : ∀ r, 1 ≤ a.c r) (h : g∈(v.data i).actors ∪ (v.data i).small)
    (hr : t.r₀≤r) : torusGauge g r ≤ v.tower.upper i r := by
  apply ((v.live i).high _ h _ hr).trans
  have h₁ : 1≤v.tower.c r := hc _
  have h₂ := one_le_exp_iff.mpr (mul_nonneg t.Cnn (v.tower.time_pos i).le)
  have hn := v.tower.Mnn i r
  change v.tower.M i r ≤ v.tower.c r * exp (t.C*v.tower.T i) *
    (1 + v.tower.M i r + (v.tower.H i:ℝ)^r)
  exact ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))).trans
    (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h₁ h₂))

end Round.Plan.Run

end HaefligerThurston.Fourier.Tower
