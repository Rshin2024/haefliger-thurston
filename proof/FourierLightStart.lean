import FourierLightPlaced
/-!
# The placed source reaches every selected initial order without a width restriction on the family
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
open AffinePlot AffinePlot.Stairs
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {A W T : ℝ} {p m b N : ℕ}


open Wall Wall.Tuples Wall.Tuples.Tensor Wall.Tuples.Bridge Wall.Tuples.Paired
open Seed
variable {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {x : Normal (Actual ι)} {cap : ℕ}

omit [DecidableEq ι] [Nonempty ι] in
lemma monotone (a : r≤cap) : source ι A T cap ⊆ source ι A T r :=
  fun g h => ⟨h.1,(Tame.gauge_mono g a).trans h.2⟩

theorem ready (v : Pass.Solution Z) (hd : 0<v.plan.d) (hW : v.plan.W₀=W+1)
    (hw : 0≤W) :
    ∀ᶠ T : ℝ in atTop, ∀ (cap m : ℕ), v.parameters.r₀≤cap → (m:ℝ)≤exp (W*T) →
      ∀ x : Normal (Actual ι),
      Terms (Seed.simplex (source ι v.plan.α T cap) v.plan.d) m x →
      (Refinement.Tuples.translations _).q (Tuples.d _ x)=0 →
      ∃ h : Launch v T cap m x, h.seed.start.w=load v m ∧
        ∀ r≤cap, h.seed.start.M r≤1 := by
  filter_upwards [Pass.ready v.path v.estimates v.counts,eventually_ge_atTop (3:ℝ),
    (tendsto_id.const_mul_atTop v.plan.budget.width).eventually_ge_atTop (log 2)]
    with T ready ht hx
  intro cap m hc hm x hu hz
  have hw' := width_of_log hw ht hm
  rw [←hW] at hw'
  obtain ⟨y,hy,he⟩ := Seed.normalize hu
  have h₁ := (class_map (matrix_right (matrix _)) he).symm.trans (Seed.cycle hz)
  have h₂ := captured hy (fun f e => e.1.trans (Seed.chart v.plan (by linarith)))
  have hn (r : ℕ) (hr : r≤cap) : high y r ≤ 1 :=
    high_le _ _ zero_le_one (fun _ e => (monotone hr (h₂ e)).2)
  have hy' := hy.relax (fun _ i => Centered.weaken (monotone hc) i)
  have hh : Pass.Window v.path T (stage v.plan y m) := by
    refine ⟨?_,width _ _ _ hx hw'⟩
    exact (hn _ hc).trans (one_le_exp_iff.mpr (mul_nonneg v.parameters.Bpos.le (by linarith)))
  obtain ⟨a,ha,t,c,r,e,⟨u⟩⟩ :=
    ready (stage v.plan y m) cap hc hh (initial v.plan hd hy' h₁ (fun _ e => e.1))
  let w : Launch v T cap m x := ⟨a,u,⟨_,ha,he,hy'⟩,t,r,c,e⟩
  refine ⟨w,?_,?_⟩
  · change a.start.w=_
    rw [ha];simp [stage,Round.Frame.footprint,frame,load]
  · change ∀ r≤cap, a.start.M r≤1
    rw [ha];exact hn

structure Attempt (v : Pass.Solution Z) (x : Chain (Space ι) (p+1)) (W : ℝ) (j : ℕ) where
  T : ℝ
  large : (j:ℝ) ≤ T
  origin : Origin x (max v.parameters.r₀ j) v.plan.α W T
  entry : Launch v T (max v.parameters.r₀ j) origin.m origin.x
  width : entry.seed.start.w=load v origin.m
  high : ∀ r≤max v.parameters.r₀ j, entry.seed.start.M r≤1

theorem attempt {y : Chain (Space ι) (p+1)} (hy : differential p y=0)
    (hd : v.plan.d=p+1) (hα : 0<v.plan.α) (hW : v.plan.W₀=W+1)
    (hw : 2*((p+1:ℕ):ℝ)*v.plan.α<W) (j : ℕ) : Nonempty (Attempt v y W j) := by
  have hw' : 0≤W := (by positivity : (0:ℝ)≤2*((p+1:ℕ):ℝ)*v.plan.α).trans hw.le
  obtain ⟨T,⟨a⟩,f,h⟩ := ((ordinary hy hα hw (max v.parameters.r₀ j)).and
    ((ready v (by omega) hW hw').and (eventually_ge_atTop (j:ℝ)))).exists
  have k := a.terms
  rw [←hd] at k
  obtain ⟨l,b,d⟩ := f _ _ (le_max_left ..) a.cost _ k a.cycle
  exact ⟨T,h,a,l,b,d⟩

end Light

end HaefligerThurston.Fourier.Tower
