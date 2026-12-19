import FourierSeedLaunch
/-!
# One input exponent for every global width and all starting times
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

open Filter Real
variable [DecidableEq ι] [Nonempty ι] {b : Prefix.Phase.Frame ι}

def Starts (v : Pass.Solution b) (d : ℕ) (α W : ℝ) :=
  ∀ᶠ T : ℝ in atTop, ∀ (cap m : ℕ), v.parameters.r₀ ≤ cap → (m:ℝ)≤exp (W*T) →
    ∀ x : Normal (Actual ι),
    Terms (simplex (source ι α T v.parameters.r₀) d) m x →
    (Refinement.Tuples.translations _).q (Tuples.d _ x)=0 →
    Nonempty (Launch v T cap m x)

theorem tower {S : TorusJets.Schedule b d} (hd : 0<d) (read : Pass.Readout S) :
    ∃ α : ℝ, 0<α ∧ ∀ W : ℝ, 0≤W →
      ∃ v : Pass.Solution b, v.plan.d=d ∧ v.plan.α=α ∧ v.plan.W₀=W+1 ∧ Starts v d α W := by
  let α := (Pass.base S d:ℝ)+1
  have h : (Pass.base S d:ℝ)<α := lt_add_one _
  refine ⟨α,(Nat.cast_nonneg _).trans_lt h,?_⟩
  intro W hw
  obtain ⟨v,hn,he,hu⟩ := Pass.choose hd read h (by linarith : 0<W+1)
  refine ⟨v,hn,he,hu,?_⟩
  have hg : 0<v.plan.d := hn.symm ▸ hd
  filter_upwards [launch v hg,eventually_ge_atTop (3:ℝ)] with T f hT
  intro cap m hc hm x u e
  have h₀ := width_of_log hw hT hm
  rw [←hu] at h₀
  rw [←hn,←he] at u
  exact f cap m hc h₀ x u e

theorem automatic (b : Prefix.Phase.Frame ι) (hd : 0<d) (h : d≤Fintype.card ι)
    (read : ∀ S : TorusJets.Schedule b d, Pass.Readout S) :
    ∃ α : ℝ, 0<α ∧ ∀ W : ℝ, 0≤W →
      ∃ v : Pass.Solution b, v.plan.d=d ∧ v.plan.α=α ∧ v.plan.W₀=W+1 ∧ Starts v d α W := by
  obtain ⟨S,_⟩ := TorusJets.universal_templates b d h
  exact tower hd (read S)

end HaefligerThurston.Fourier.Tower.Seed
