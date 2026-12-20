import FourierTowerCopies
/-!
# One public local-to-global theorem on towers of actual lifts

A geometric successor relation is supplied on finite data. Its numerical
tests need only hold when the adaptive stage is affordable. The output
includes signed old actors, all low and high margins, levels and actual
joint smooth estimates with one common witness.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Problem
open Filter Real AffinePlot AffinePlot.Sheets
open scoped Topology ContDiff
universe v
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {D : Type v} {p : Bootstrap.Parameters}
    {N d k h A : ℕ} {α β θ δ : ℝ} {P : Problem ι D} {a : J → Bootstrap.Seed p D}

namespace Run
variable (u : P.Run a A α)

theorem inverse_actor (hd : 0<δ) (hu : δ≤1/2) (hb : ∀ ν, Budget A δ (a ν).T₀)
    (r : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∀ q, ∀ g ∈ u.actors q, torusGauge g r ≤ C ∧ torusGauge g⁻¹ r ≤ C := by
  obtain ⟨B,hB,e⟩ := u.actors_bounded r
  have he := inversePrice_ge ι r
  have h := le_mul_of_one_le_left (zero_le_one.trans hB) (by linarith : 1 ≤ inversePrice ι r)
  exact ⟨_,hB.trans h,fun q g hg => ⟨(e q g hg).trans h,
    inverse_linear ((u.actors_small hd hb _ _ hg).trans hu) (e q g hg)⟩⟩

omit [DecidableEq ι] in
def variations (q : Row J) := u.motions q ∪ u.inputs q

omit [DecidableEq ι] in
lemma all_motion (ha : 1/3≤α) (hc : ∀ ν r, p.r₀≤r → 1≤(a ν).c r) :
    Motion u.family u.variations := by
  have h := u.input_motion ha hc
  exact ⟨fun q g hg => hg.elim (u.motion.low q g) (h.low q g),
    fun q g hg => hg.elim (u.motion.high q g) (h.high q g)⟩

theorem smooth_arrays {I : Type} {b : ThinArray.Weight I} {w : ThinArray.Witness b}
    {q : I → Row J} {m : ℕ} (ha : 1/3≤α) (hc : ∀ ν r, p.r₀≤r → 1≤(a ν).c r)
    (hd : 0<δ) (hu : δ≤1/2) (hb : ∀ ν, Budget A δ (a ν).T₀)
    (hw : Assembly.Rates.Dominates (u.family.T ∘ q) w.val)
    (x : I → Fin (m+1) → Lifts ι) (y : I → Lifts ι)
    (hy : ∀ i, y i ∈ u.actors (q i)) (hx : ∀ i j, x i j * (y i)⁻¹ ∈ u.variations (q i)) :
    ThinArray.Extension w (fun i (t : Point m) z =>
      mix (fun j => action (x i j) (action (y i)⁻¹ z)) t.val - z) ∧
    ThinArray.Extension w (fun i (t : Point m) z =>
      mix (fun j => action (x i j) z) t.val - action (y i) z) ∧
    ThinArray.CostField w (fun i => displacement (y i)) ∧
    ThinArray.CostField w (fun i => displacement (y i)⁻¹) := by
  have h := u.all_motion ha hc
  refine ⟨h.normalized_plots hw hx,h.varying_plots u.motion hw hx (fun i => u.actor (hy i)),
    u.motion.actor_cost w (ν:=fun i => (q i).1) (fun i => u.actor (hy i)),
    ⟨fun _ => (regular _).smooth,fun r => ?_⟩⟩
  obtain ⟨C,hC,e⟩ := u.inverse_actor hd hu hb r
  exact ⟨_,Rapid.Moderate.const w.val (zero_le_one.trans hC),
    fun i => (Tame.size _ _).mono le_rfl (e _ _ (hy i)).2⟩

end Run

structure Conclusion (u : P.Run a A α) (h : ℕ) (β θ δ : ℝ) : Prop where
  valid : ∀ ν i, P.valid i ((u.path ν).stage i).payload
  links : ∀ ν i, P.link i ((u.path ν).stage i).payload ((u.path ν).stage (i+1)).payload
  ready : ∀ q : Row J, (u.family.X q.1).Ready q.2
  low : ∀ ν i, P.Low (a ν) h β θ δ i ((u.path ν).stage i)
  carry : ∀ q, ∀ g ∈ u.inputs (succ q), torusGauge g 1 ≤ exp (-α*(p.κ*u.family.T q))
  small : ∀ q, ∀ g ∈ u.actors q, torusGauge g 1 ≤ δ
  bounded : ∀ r, ∃ C : ℝ, 1≤C ∧ ∀ q, ∀ g ∈ u.actors q, torusGauge g r ≤ C ∧ torusGauge g⁻¹ r ≤ C
  rapid : ∀ r, ∃ C : ℝ, 1≤C ∧ ∀ q, ∀ g ∈ u.variations q, torusGauge g r ≤ C*exp (-(1/10)*u.family.T q)
  variations : ∀ q, ∀ g ∈ u.variations q, ∀ r≤h+1, torusGauge g r ≤ exp (-(1/10)*u.family.T q)
  unbounded : Tendsto u.family.order cofinite atTop
  radius : Tendsto (fun q => log (u.family.H q:ℝ)/u.family.T q) cofinite (𝓝 0)
  width : Tendsto (fun q => u.family.width q/u.family.T q) cofinite (𝓝 0)
  gap : Assembly.Rates.Dominates u.family.T u.family.witness.val

theorem complete (v : Margins ι p N d k h α β θ)
    (hd : 0<δ) (hu : δ≤1/2) (ha : 1/3≤α) (hc : ∀ ν r, p.r₀≤r → 1≤(a ν).c r)
    (data : InitialData a) (init : ∀ ν, P.Start (a ν) A α β θ δ)
    (step : ∀ ν, P.Next (a ν) A h α β θ δ) :
    ∃ u : P.Run a A α, Conclusion u h β θ δ := by
  obtain ⟨u⟩ := build v hd (hu.trans (by norm_num)) data init step
  have hb := fun ν => (init ν).budget
  have hm := u.all_motion ha hc
  refine ⟨u,fun ν i => ((u.path ν).input i).valid,fun ν i => ((u.path ν).step i).link,
    u.family.ready,?_,u.carry,u.actors_small hd hb,u.inverse_actor hd hu hb,hm.uniform,
    hm.base v.motion ?_,u.family.adaptive,u.family.radius_small,u.family.width_small,u.family.witness_gap⟩
  · intro ν i
    have hz : i=0 → (u.path ν).stage i=(a ν).start :=
      fun e => by rw [e,(u.path ν).start]
    exact ((u.path ν).input i).prepare v hd (hu.trans (by norm_num)) (init ν).budget (init ν).time hz
      (((a ν).sameAt _ (u.path ν).start i).ready ((u.path ν).ready i))
  · intro ν
    change Paid _ _ (p.κ^0 * (a ν).T₀) _
    rw [pow_zero,one_mul]
    exact (init ν).time.motion

end HaefligerThurston.Fourier.Tower.Problem
