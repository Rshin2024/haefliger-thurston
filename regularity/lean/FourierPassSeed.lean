import FourierPassChoose
/-!
# A common start threshold before the initial chain and all high orders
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


def cost (Q : Round.Plan ι α) (r : ℕ) :=
  max 1 (Mix.reserve ι Q.n Q.z Q.D (Mix.signedCost ι Q.raw) r)

lemma cost_one (Q : Round.Plan ι α) (r : ℕ) : 1≤cost Q r := le_max_left _ _

theorem seed_exists (u : Route S Q₀.precision) :
    ∀ᶠ T : ℝ in atTop, ∀ (st : Bootstrap.Stage (Round.Frame ι)) (cap : ℕ),
      α.r₀≤cap → st.M α.r₀ ≤ exp (α.B*T) → st.w≤T →
      ∃ a : Bootstrap.Seed α (Round.Frame ι), a.start=st ∧ a.T₀=T ∧ a.c=cost Q₀ ∧
        a.cap₀=cap ∧ Begin u a := by
  have h : Tendsto (fun T : ℝ => T) atTop atTop := tendsto_id
  have ht := α.εpos.trans_le Q₀.budget.radius
  have eq : Tendsto (fun T : ℝ => exp (-T)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (h.const_mul_atTop α.εpos).eventually_ge_atTop 1,
    (h.const_mul_atTop (by linarith [α.εpos] : 0<α.ε/2)).eventually_ge_atTop α.cost,
    eventually_ge_atTop ((α.r₀:ℝ)*α.cost),
    Real.tendsto_exp_atTop.eventually_ge_atTop (cost Q₀ α.r₀),
    Tower.early α Q₀.budget.margin ht,
    budget_eventually (2^Q₀.D*Q₀.p) (Mix.threshold_pos Q₀.z Q₀.D),
    Initial.uniform_constants Q₀.size 1 Q₀.d,u.eventual,
    eq.eventually_le_const (Mix.threshold_pos Q₀.z Q₀.D)]
    with T a b c d e f g i j l
  intro st cap hcap hs hw
  let t : Bootstrap.Seed α (Round.Frame ι) :=
    ⟨st,T,cost Q₀,cap,fun r => zero_le_one.trans (cost_one _ r),a,b,c,d,hcap,hs,e,hw⟩
  exact ⟨t,rfl,rfl,rfl,rfl,⟨f,g,i.1,i.2,fun _ _ => le_max_right _ _⟩,j,l⟩

structure Window (_u : Route S Q₀.precision) (T : ℝ)
    (st : Bootstrap.Stage (Round.Frame ι)) : Prop where
  small : st.M α.r₀ ≤ exp (α.B*T)
  width : st.w ≤ T

lemma ready (u : Route S Q₀.precision) (e : Estimate u) (c : Counts u) :
    ∀ᶠ T : ℝ in atTop, ∀ (st : Bootstrap.Stage (Round.Frame ι)) (cap : ℕ),
      α.r₀≤cap → Window u T st →
      (∀ a : Bootstrap.Seed α (Round.Frame ι), a.start=st → a.T₀=T → Q₀.live a 0 a.start) →
      ∃ a : Bootstrap.Seed α (Round.Frame ι), a.start=st ∧ a.T₀=T ∧ a.c=cost Q₀ ∧
        a.cap₀=cap ∧ Begin u a ∧ Nonempty (Q₀.Run a) := by
  filter_upwards [seed_exists u] with T h
  intro st cap hc hs hi
  obtain ⟨a,f,g,b,d,p⟩ := h st cap hc hs.small hs.width
  exact ⟨a,f,g,b,d,p,run e p c (hi a f g)⟩

end HaefligerThurston.Fourier.Tower.Pass
