import FourierSeedLive
/-!
# The initial finite cycle gives the entire adaptive paired tower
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

open Real Filter
variable [DecidableEq ι] [Nonempty ι] {t : Bootstrap.Parameters} {b : Prefix.Phase.Frame ι}

def source (ι : Type) [Fintype ι] (α T : ℝ) (r : ℕ) :=
  {g : Lifts ι | torusGauge g 1 ≤ exp (-α*T) ∧ torusGauge g r ≤ 1}

structure Launch (v : Pass.Solution b) (T : ℝ) (cap m : ℕ) (x : Normal (Actual ι)) where
  seed : Bootstrap.Seed v.parameters (Round.Frame ι)
  run : v.plan.Run seed
  initial : ∃ y, seed.start = stage v.plan y m ∧ classes (attach _ x) = classes y ∧
    Terms (centered (source ι v.plan.α T v.parameters.r₀) v.plan.d) m y
  time : seed.T₀=T
  cap_eq : seed.cap₀=cap
  costs : seed.c=Pass.cost v.plan
  start : Pass.Begin v.path seed

theorem launch (v : Pass.Solution b) (hd : 0<v.plan.d) :
    ∀ᶠ T : ℝ in atTop, ∀ (cap m : ℕ), v.parameters.r₀ ≤ cap →
      log (2+((m+1:ℕ):ℝ)) ≤ v.plan.W₀*T →
      ∀ x : Normal (Actual ι),
      Terms (simplex (source ι v.plan.α T v.parameters.r₀) v.plan.d) m x →
      (Refinement.Tuples.translations _).q (Tuples.d _ x)=0 →
      Nonempty (Launch v T cap m x) := by
  let p := v.plan
  have w := v.plan.budget.width
  filter_upwards [Pass.ready v.path v.estimates v.counts,eventually_ge_atTop (2:ℝ),
    (tendsto_id.const_mul_atTop w).eventually_ge_atTop (log 2)]
    with T ready ht hx
  intro cap m hc hw x hu hcy
  obtain ⟨y,hy,h⟩ := normalize hu
  have a := cycle hcy
  have h₁ : classes ((matrix (Actual ι)).d y) = 0 := (class_map (matrix_right _) h).symm.trans a
  have h₂ := captured hy (fun f e => e.1.trans (chart p ht))
  have hh : Pass.Window v.path T (stage p y m) := by
    refine ⟨?_,width _ _ _ hx hw⟩
    exact (high_le y _ zero_le_one (fun f e => (h₂ e).2)).trans
      (one_le_exp_iff.mpr (mul_nonneg v.parameters.Bpos.le (by linarith)))
  obtain ⟨a,ha,t,c,r,e,⟨u⟩⟩ :=
    ready (stage p y m) cap hc hh (initial p hd hy h₁ (fun _ e => e.1))
  exact ⟨a,u,⟨_,ha,h,hy⟩,t,r,c,e⟩

lemma width_of_log {W : ℝ} (hw : 0≤W) (ht : 3≤T) (e : (m:ℝ)≤exp (W*T)) :
    log (2+((m+1:ℕ):ℝ)) ≤ (W+1)*T := by
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [add_mul,one_mul,exp_add,Nat.cast_add,Nat.cast_one]
  have h₀ := one_le_exp_iff.mpr (mul_nonneg hw (by linarith : 0≤T))
  have h₁ := (by linarith : 4≤T+1).trans (add_one_le_exp T)
  nlinarith

end HaefligerThurston.Fourier.Tower.Seed
