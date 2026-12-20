import FourierPassReturn
/-!
# The outgoing high power is fixed before choosing the bootstrap order
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Tensor
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Paired
open scoped Classical
variable [DecidableEq ι] [Nonempty ι] {α : Bootstrap.Parameters}
  {Q₀ : Round.Plan ι α}
  {seed : Bootstrap.Seed α (Round.Frame ι)} {st : Bootstrap.Stage (Round.Frame ι)}
  {S : TorusJets.Schedule b Q₀.d} {u : Route S Q₀.precision}


structure Estimate (u : Route S Q₀.precision) : Prop extends Fits u where
  cost : ((u.prices 0).power:ℝ) ≤ α.C
  fee : ∀ r, (u.prices 0).coef r ≤ Q₀.raw r

structure Begin (u : Route S Q₀.precision) (seed : Bootstrap.Seed α (Round.Frame ι)) : Prop where
  start : Q₀.Start seed
  clock : u.Clock (exp (-seed.T₀))
  small : exp (-seed.T₀) ≤ Mix.threshold Q₀.z Q₀.D

lemma Begin.current (a : Begin u seed) (m : ℕ) : u.Clock (now seed m) :=
  a.clock.mono (now_pos _ _) (now_le _ _)

lemma Estimate.base (u₀ : Estimate u) (a : Begin u seed) (hz : m=0 → st=seed.start) :
    Mix.Base (seed.view st) m (u.letters seed m st) (Mix.threshold Q₀.z Q₀.D) Q₀.raw := by
  have hm := a.current m
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact (Route.small hx).trans ((pow_le_of_le_one hm.pos.le (Row.simple hm.small)
      (by norm_num : 4≠0)).trans ((now_le _ _).trans a.small))
  · rintro _ ⟨x,hx,rfl⟩ r hr
    have hs : ((now seed m)^(u.prices 0).power)⁻¹ ≤ exp (α.C*(seed.view st).T m) := by
      rw [now,←exp_nat_mul,←exp_neg,exp_le_exp]
      change -(_ * -time seed m) ≤ α.C*time seed m
      linarith [mul_le_mul_of_nonneg_right u₀.cost (time_pos seed m).le]
    apply (Route.high hx hr).trans
    rw [Price.val,Pass.high,rawBase,view_M hz,←mul_assoc]
    have hn := st.nn r
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (u₀.fee r) hs (inv_nonneg.mpr (pow_nonneg hm.pos.le _))
        (zero_le_one.trans (Q₀.rawOne _))) (zero_le_one.trans (allowance_ge st r))

lemma centered (hm : u.Clock (now seed m))
    {z : Col st.payload.index (Actual ι)} (ok : (seed.view st).Ready m)
    (g : Q₀.allowed ok (u.letters seed m st))
    (a : Prelim.Centered st.payload.h (↑st.payload.kept) (Q₀.d+1) Q₀.d
      (u.last seed m st) z) :
    Round.Literal (↑st.payload.kept) st.payload.h Q₀.d (Q₀.d+1)
      (g.guard.scale.near 0 false) z := by
  obtain ⟨j,hj,e,w,l,h₀,v,rfl⟩ := a
  refine ⟨j,hj,w,e,l,by omega,h₀,?_,rfl⟩
  intro x hx y hy
  have a := v x hx
  have b := v y hy
  have eh := (Route.close hm a).trans (Route.close hm b).symm
  have hv : now seed m^2+now seed m^2 ≤ now seed m*Tower.allowance (seed.view st) m Q₀.θ := by
    have h := pow_le_of_le_one hm.pos.le (Row.simple hm.small) (by norm_num : 2≠0)
    have q := allowance_two (seed.view st) m Q₀.budget.radius
    linarith [mul_le_mul_of_nonneg_left q hm.pos.le]
  have he := g.guard.start (f:=false) (Route.used a) (Route.used b) (eh.mono hv)
  rwa [Route.project a,Route.project b] at he

theorem correction (hm : u.Clock (now seed m))
    {z : Col st.payload.index (Actual ι)} (ok : (seed.view st).Ready m)
    {g : Q₀.allowed ok (u.letters seed m st)} (he : Mix.Output ok Q₀.budget.radius (Mix.carry α) g)
    (a : Terms (Prelim.Centered st.payload.h (↑st.payload.kept) (Q₀.d+1) Q₀.d
      (u.last seed m st)) l z) :
    Round.Packet (seed.view st) m (↑st.payload.kept) st.payload.h Q₀.d (Q₀.d+1)
      false l (-z) :=
  Round.interpret he (a.neg.relax (fun _ => centered hm ok g)) (Nat.zero_le _)

end HaefligerThurston.Fourier.Tower.Pass
