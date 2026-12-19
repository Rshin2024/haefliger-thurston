import FourierTowerIteration
/-!
# Uniform outputs of the chosen refinement towers

Only initial high gauges, initial caps and the normalized initial widths
enter the simultaneous assumptions. The coordinates of a state can be
arbitrary, including a different finite system of chain labels in each
stage.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Problem
open Filter Real AffinePlot.Sheets
open scoped Topology ContDiff
universe v
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {D : Type v}
    {p : Bootstrap.Parameters} {N d k h A : ℕ} {α β θ δ : ℝ}
    {P : Problem ι D} {a : J → Bootstrap.Seed p D}

structure InitialData (a : J → Bootstrap.Seed p D) : Prop where
  proper : Assembly.Rates.Proper (fun ν => (a ν).T₀)
  orders : ∀ r, p.r₀≤r → ∀ᶠ ν in cofinite,
    r≤(a ν).cap₀ ∧ (a ν).start.M r ≤ exp (p.B*(a ν).T₀) ∧ (a ν).c r ≤ exp (a ν).T₀
  width : Tendsto (fun ν => (a ν).start.w / (a ν).T₀) cofinite (𝓝 0)

lemma single_data (a : Bootstrap.Seed p D) : InitialData (fun _ : Unit => a) where
  proper _ := Set.toFinite _
  orders _ _ := eventually_cofinite.mpr (Set.toFinite _)
  width := by rw [tendsto_def];exact fun _ _ => Set.toFinite _

structure Run (P : Problem ι D) (a : J → Bootstrap.Seed p D) (A : ℕ) (α : ℝ) where
  path : ∀ ν, P.Path (a ν) A α
  data : InitialData a

theorem build (v : Margins ι p N d k h α β θ) (hd : 0<δ) (hu : δ≤1)
    (data : InitialData a) (init : ∀ ν, P.Start (a ν) A α β θ δ)
    (step : ∀ ν, P.Next (a ν) A h α β θ δ) : Nonempty (P.Run a A α) :=
  ⟨fun ν => Classical.choice (construct v hd hu (init ν) (step ν)),data⟩

namespace Run
variable (u : P.Run a A α)

def family : Family J p where
  X ν := (u.path ν).tower
  localStep ν := (u.path ν).bounds
  proper := by simpa only [Path.tower,Bootstrap.Seed.asTower,pow_zero,one_mul] using u.data.proper
  initial r hr := by
    filter_upwards [u.data.orders r hr] with ν he
    refine ⟨by simpa [Path.tower,Bootstrap.Seed.asTower] using he.1,hr,?_,?_⟩
    · simpa [Path.tower,Bootstrap.Seed.asTower,(u.path ν).start] using he.2.1
    · simpa [Path.tower,Bootstrap.Seed.asTower] using he.2.2
  size := by
    have he : (fun ν => (u.path ν).tower.w 0 / (u.path ν).tower.T 0) =
        fun ν => (a ν).start.w / (a ν).T₀ := by
      funext ν;simp [Path.tower,Bootstrap.Seed.asTower,(u.path ν).start]
    rw [he];exact u.data.width

def motions (q : Row J) := (u.path q.1).motions q.2
def actors (q : Row J) := (u.path q.1).actors q.2
def inputs (q : Row J) := (u.path q.1).inputs q.2

omit [DecidableEq ι] in
lemma motion : Motion u.family u.motions :=
  ⟨fun q => (u.path q.1).low q.2,fun q => (u.path q.1).high q.2⟩

omit [DecidableEq ι] in
lemma actor {q : Row J} {g : Lifts ι} (h : g ∈ u.actors q) :
    Actor u.motions q.1 A g := by
  obtain ⟨w,hw,hv,e⟩ := (u.path q.1).old _ _ h
  exact ⟨w,⟨hw,fun z hz => (hv z hz).2⟩,e⟩

omit [DecidableEq ι] in
theorem actors_bounded (r : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∀ q, ∀ g ∈ u.actors q, torusGauge g r ≤ C := by
  obtain ⟨C,hC,h⟩ := u.motion.high_actor A r
  exact ⟨C,hC,fun _ _ hg => h _ _ (u.actor hg)⟩

omit [DecidableEq ι] in
theorem actors_small (hd : 0<δ) (hb : ∀ ν, Budget A δ (a ν).T₀)
    (q : Row J) (g : Lifts ι) (hg : g ∈ u.actors q) : torusGauge g 1 ≤ δ := by
  have hh := hb q.1
  have e : u.family.clock.first q.1 = (a q.1).T₀ := by
    change p.κ^0 * (a q.1).T₀ = _;rw [pow_zero,one_mul]
  rw [←e] at hh
  exact u.motion.low_actor hd hh (u.actor hg)

omit [DecidableEq ι] in
lemma carry (q : Row J) (g : Lifts ι) (hg : g ∈ u.inputs (succ q)) :
    torusGauge g 1 ≤ exp (-α*(p.κ*u.family.T q)) := by
  rw [←u.family.scale]
  exact ((u.path (succ q).1).input (succ q).2).fine _ hg

omit [DecidableEq ι] in
lemma input_motion (ha : 1/3≤α) (hc : ∀ ν r, p.r₀≤r → 1≤(a ν).c r) :
    Motion u.family u.inputs := by
  constructor
  · intro q g hg
    apply (((u.path q.1).input q.2).fine _ hg).trans
    change exp (-α*u.family.T q) ≤ _
    exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right ha (u.family.pos q).le])
  · intro q g hg r hr
    have h₀ := ((u.path q.1).input q.2).norms g (Or.inr hg) r hr
    apply h₀.trans
    let X := u.family.X q.1
    have hc' : 1≤X.c r := hc _ _ hr
    have hd := one_le_exp_iff.mpr (mul_nonneg p.Cnn (X.time_pos q.2).le)
    have hm := X.Mnn q.2 r
    change X.M q.2 r ≤ X.c r * exp (p.C*X.T q.2) * (1+X.M q.2 r+(X.H q.2:ℝ)^r)
    exact ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))).trans
      (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hc' hd))

end Run
end HaefligerThurston.Fourier.Tower.Problem
