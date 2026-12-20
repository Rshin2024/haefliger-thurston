import FourierSeedStream
/-!
# Uniform launches retaining the exact initial norms and prices
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Seed
open Finsupp hiding some
open Wall Wall.Tuples.Tensor Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped Classical
variable {ι : Type} [Fintype ι] {k n d p m r L : ℕ}
    {U : Set (Lifts ι)} {x : Normal (Actual ι)} {y : Col Unit (Actual ι)}
    {T δ : ℝ}

open Filter Real Bootstrap.Diagonal
open scoped Topology
variable [DecidableEq ι] [Nonempty ι] {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {b : ℕ→ℕ} {z : ℕ→Normal (Actual ι)} {f : ℕ→Set (Lifts ι)} {cap : ℕ}

def load (v : Pass.Solution Z) (m : ℕ) :=
  max (log 2/v.plan.W) (log (2+((m+1:ℕ):ℝ))/v.plan.W₀)

lemma at_start (v : Pass.Solution Z) (hd : 0<v.plan.d) (m : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ (cap : ℕ), v.parameters.r₀≤cap →
    ∀ (x : Normal (Actual ι)) (y : Col Unit (Actual ι)),
      classes (attach _ x)=classes y →
      Terms (centered (source ι v.plan.α T v.parameters.r₀) v.plan.d) m y →
      (Refinement.Tuples.translations _).q (Tuples.d _ x)=0 →
      ∃ h : Launch v T cap m x, h.seed.start.M=high y ∧ h.seed.start.w=load v m ∧
        Gauge.Charted h.trace (Diagram.diagramRate v.plan.p) := by
  filter_upwards [Pass.ready v.path v.estimates v.counts,eventually_ge_atTop (2:ℝ),
    (tendsto_id.const_mul_atTop v.plan.budget.width).eventually_ge_atTop (log 2),
    (tendsto_id.const_mul_atTop v.plan.globalPos).eventually_ge_atTop (log (2+((m+1:ℕ):ℝ))),
    budget_eventually (2^v.plan.D*v.plan.p) (Gauge.threshold_pos (Diagram.diagramRate v.plan.p))]
    with T ready ht hw hc hb
  intro cap hcap x y he hu hz
  have h₁ := (class_map (matrix_right (matrix _)) he).symm.trans (cycle hz)
  have h₂ := captured hu (fun f e => e.1.trans (chart v.plan ht))
  have hh : Pass.Window v.path T (stage v.plan y m) := by
    refine ⟨?_,width _ _ _ hw hc⟩
    exact (high_le y _ zero_le_one (fun f e => (h₂ e).2)).trans
      (one_le_exp_iff.mpr (mul_nonneg v.parameters.Bpos.le (by linarith)))
  obtain ⟨a,ha,t,c,r,e,⟨u⟩⟩ :=
    ready (stage v.plan y m) cap hcap hh (initial v.plan hd hu h₁ (fun _ e => e.1))
  let w : Launch v T cap m x := ⟨a,u,⟨_,ha,he,hu⟩,t,r,c,e⟩
  refine ⟨w,?_,?_,w.charted hb⟩
  · change a.start.M=_
    rw [ha];rfl
  · change a.start.w=_
    rw [ha];simp [stage,Round.Frame.footprint,frame,load]

structure Series (v : Pass.Solution Z) (b : ℕ→ℕ) (z : ℕ→Normal (Actual ι)) (m : ℕ) where
  k : ℕ→ℕ
  norms : ℕ→ℕ→ℝ
  err : ℕ→ℝ
  unbounded : Tendsto k atTop atTop
  pos : ∀ j, 0<b j
  large : Tendsto b atTop atTop
  trial : ∀ j, Trial v.parameters b norms (Pass.cost v.plan) err v.plan.α j (k j)
  entry : ∀ j, Launch v (Bootstrap.Diagonal.time b j (k j))
    ⌊Bootstrap.Diagonal.time b j (k j)⌋₊ m (z j)
  start : ∀ j, (entry j).seed.start.M=norms j
  width : ∀ j, (entry j).seed.start.w=load v m
  charted : ∀ j, Gauge.Charted (entry j).trace (Diagram.diagramRate v.plan.p)

end HaefligerThurston.Fourier.Tower.Seed
