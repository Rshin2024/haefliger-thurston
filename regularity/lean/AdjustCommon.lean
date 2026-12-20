import AdjustOrdinary

/-! A common modified gate for a whole tail of prescribed towers. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι I J X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d δ ε : ℝ}  {R : Gauge.Rates}
    open Fourier.Tower Filter
open scoped Topology
variable [DecidableEq ι] [Nonempty ι] {b₀ : Bootstrap.Parameters}
    {O : Round.Plan ι b₀} {τ : Trace O J} {ν : J}

variable {x : Normal (Actual ι)} {D : Gate ι O.d t}

open AffinePlot.Stairs
variable {W₀ : ℝ} {x₀ : AffinePlot.Chain (Space ι) (p+1)}
    {v : Pass.Solution (Prefix.Phase.standard ι)}

section family
variable {τ : Trace O ℕ} {z : ℕ → Normal (Actual ι)}

lemma family_decay (τ : Trace O ℕ) :
    Tendsto (fun i : ℕ => Gauge.shrink τ (i,0)) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => (i,(0:ℕ))) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact Function.Injective.tendsto_cofinite (fun _ _ a => (Prod.mk.inj a).1)
  have t := (τ.family.diverge.comp h).const_mul_atTop (by norm_num : (0:ℝ)<1/10)
  simpa only [Gauge.shrink,Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp t

theorem common (h : 0<O.d) (ht : stepCost ι O.d ≤ t)
    (w : ∀ᶠ j in atTop, Nonempty (Case τ j t R m (z j))) :
    ∃ (R' : Gauge.Rates) (M : ℕ), R'.small = R.small ∧
      ∀ᶠ j in atTop, Nonempty (Output τ j t R' m M (z j)) := by
  obtain ⟨k,t₀⟩ := eventually_atTop.1 w
  let a (j : ℕ) := Classical.choice (t₀ (j+k) (Nat.le_add_left _ _))
  have g : Tendsto (fun j => ((a j).input h).height) atTop (𝓝 0) := by
    have e (j) : ((a j).input h).height = Gauge.shrink τ (j+k,0) := (a j).scale 0
    simp only [e]
    exact (family_decay τ).comp (tendsto_add_atTop_nat k)
  obtain ⟨P⟩ := Triangle.choose ι O.d t (required ι O.d) R
  obtain ⟨B,_,v⟩ := batch P (by unfold stepCost at ht;omega) g
  refine ⟨increase R B,P.M,rfl,?_⟩
  obtain ⟨m₀,c⟩ := eventually_atTop.1 v
  refine eventually_atTop.2 ⟨m₀+k,?_⟩
  intro i e
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ i)
  rw [add_comm k l]
  exact (a l).produce h ht P.M (c l (by omega))

end family
end HaefligerThurston.Sheets.Adjust
