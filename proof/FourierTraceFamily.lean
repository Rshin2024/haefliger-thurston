import FourierTraceHistory
/-!
# Uniform over all occurrences in a cofinite family of actual runs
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

structure Trace (Q : Round.Plan ι t) (J : Type) where
  seed : J → Bootstrap.Seed t (Round.Frame ι)
  path : ∀ j, Q.Run (seed j)
  start : ∀ j, Q.Start (seed j)
  positive : ∀ j r, 1≤(seed j).c r
  initial : Problem.InitialData seed


namespace Trace
variable {Q : Round.Plan ι t} {q : Row J} (u : Trace Q J)

def family : Family J t where
  X j := (u.path j).tower
  localStep j := (u.path j).bounds
  proper := by simpa only [Round.Plan.Run.tower,Bootstrap.Seed.asTower,pow_zero,one_mul] using u.initial.proper
  initial r hr := by
    filter_upwards [u.initial.orders r hr] with j he
    refine ⟨by simpa [Round.Plan.Run.tower,Bootstrap.Seed.asTower] using he.1,hr,?_,?_⟩
    · simpa [Round.Plan.Run.tower,Bootstrap.Seed.asTower,(u.path j).start] using he.2.1
    · simpa [Round.Plan.Run.tower,Bootstrap.Seed.asTower] using he.2.2
  size := by
    have he : (fun j => (u.path j).tower.w 0 / (u.path j).tower.T 0) =
        fun j => (u.seed j).start.w / (u.seed j).T₀ := by
      funext j;simp [Round.Plan.Run.tower,Bootstrap.Seed.asTower,(u.path j).start]
    rw [he];exact u.initial.width

def frame (q : Row J) := (u.path q.1).data q.2
def fresh (q : Row J) := (u.path q.1).born q.2
def limits (q : Row J) : Set (Lifts ι) := {g | torusGauge g 1 ≤ exp (-u.family.T q/3) ∧
  ∀ r, t.r₀≤r → torusGauge g r ≤ u.family.upper q r}

lemma fresh_ok (q : Row J) : u.fresh q ⊆ u.limits q :=
  fun _ h => (u.path q.1).bounds_new h

lemma small_ok (q : Row J) : (u.frame q).small ⊆ u.limits q :=
  fun _ h => ⟨(u.path q.1).small h,
    fun _ hr => (u.path q.1).high (u.positive _) (Or.inr h) hr⟩

lemma motion : Motion u.family u.limits :=
  ⟨fun _ _ h => h.1,fun _ _ h => h.2⟩

lemma budget (j : J) : Budget (2^Q.D*Q.p) (Mix.threshold Q.z Q.D) (u.family.clock.first j) := by
  change Budget _ _ ((u.path j).tower.T 0)
  rw [(u.path j).first];exact (u.start _).budget

def Born (q : Row J) (g : Lifts ι) := Actor u.limits q.1 (2^Q.D*Q.p) g

lemma actor (h : g∈(u.frame q).actors) : u.Born q g := by
  let v := u.path q.1
  have c := v.live q.2
  obtain ⟨l,e,f⟩ := c.data.cover c.past (Mix.threshold_pos _ _) (Round.threshold _ _)
    (u.start q.1).budget g h
  exact ⟨l,⟨e.limit,fun z hz => u.fresh_ok (q.1,z.1) (v.history (e.source z hz))⟩,f⟩

lemma active (h : u.Born q g) : torusGauge g 1 ≤ Mix.threshold Q.z Q.D :=
  u.motion.low_actor (Mix.threshold_pos _ _) (u.budget q.1) h

theorem bounded (r : ℕ) : ∃ B : ℝ, 1≤B ∧ ∀ q g, u.Born q g →
    torusGauge g r ≤ B ∧ torusGauge g⁻¹ r ≤ B := by
  obtain ⟨C,c,h⟩ := u.motion.high_actor (2^Q.D*Q.p) r
  have z : C ≤ inversePrice ι r*C :=
    le_mul_of_one_le_left (zero_le_one.trans c) (one_le_two.trans (inversePrice_ge _ _))
  exact ⟨_,c.trans z,fun q g e =>
    ⟨(h _ _ e).trans z,inverse_linear ((u.active e).trans (Mix.threshold_le _ _)) (h _ _ e)⟩⟩

end Trace

end HaefligerThurston.Fourier.Tower
