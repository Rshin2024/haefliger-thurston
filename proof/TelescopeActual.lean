import TelescopeRun
import HigherRealTorusOffer

/-! Unconditional tower identity up to the ambient dimension for
all sufficiently small inputs. The values here are tagged functions.
Regularity on every used cell is an additional assertion. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Fourier Fourier.Tower Fourier.Tower.Round
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall Wall.Tuples.Bridge Wall.Tuples.Tensor Wall.Tuples.Paired
open HaefligerThurston.Telescope
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m : ℕ}
    {t : Bootstrap.Parameters} {Q : Plan ι t} {seed : Bootstrap.Seed t (Frame ι)}
open Filter Real
variable {d : ℕ} {b : Prefix.Phase.Frame ι} {v : Pass.Solution b}
    {T : ℝ} {x : Normal (Actual ι)} {cap : ℕ}

def original (R : Q.Run seed) (x : Normal (Actual ι)) :=
  Finsupp.single (Ladder.Index.level (S:=ladder R) 0 (result R 0).mark.at0)
    (orbit _ ((Torus.style ι).lift x))

def BoundsInLimit (R : Q.Run seed) (x : Normal (Actual ι)) :=
  (∀ m, (records R).verticalSum m ∈ (vertical (Torus.actionOf ι)).totalGrade
    (ladder R).degree (Q.d+1)) ∧
  ∀ n m, n ≤ m → ∀ i, (ladder R).time i < n →
    (records R).verticalSum n i = (records R).verticalSum m i ∧
    (vertical (Torus.actionOf ι)).run (ladder R).totalMatrix ((records R).verticalSum n) i =
      original R x i

theorem telescope (e : Seed.Launch v T cap m x) : BoundsInLimit e.run x := by
  obtain ⟨y,a,c,_⟩ := e.initial
  have z : e.seed.start.payload = Seed.frame y m := by rw [a];rfl
  refine ⟨(records e.run).dimension,fun n m hn i hi => ⟨(records e.run).stable hi hn,?_⟩⟩
  rw [(records e.run).stable_boundary hi,start_value _ c z]
  rfl

def admits (v : Pass.Solution b) (d : ℕ) (α W : ℝ) :=
  ∀ᶠ T : ℝ in atTop, ∀ (cap m : ℕ), v.parameters.r₀ ≤ cap → (m:ℝ)≤exp (W*T) →
    ∀ x : Normal (Actual ι),
    Terms (Seed.simplex (Seed.source ι α T v.parameters.r₀) d) m x →
    (Refinement.Tuples.translations _).q (Refinement.Tuples.d _ x)=0 →
    ∃ e : Seed.Launch v T cap m x, BoundsInLimit e.run x

theorem from_real (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hd : 0 < d) (h : d ≤ Fintype.card ι) :
    ∃ α : ℝ, 0 < α ∧ ∀ W : ℝ, 0 ≤ W →
      ∃ (b : Prefix.Phase.Frame ι) (v : Pass.Solution b),
        v.plan.d = d ∧ v.plan.α = α ∧ v.plan.W₀ = W+1 ∧ admits v d α W := by
  obtain ⟨S,c⟩ := TorusCalc.all_passes ι d h
  obtain ⟨α,a,u⟩ := Seed.tower hd c
  refine ⟨α,a,?_⟩
  intro W hW
  obtain ⟨v,x,y,z,t⟩ := u W hW
  refine ⟨_,v,x,y,z,?_⟩
  filter_upwards [t] with T hT
  intro cap m hu hm x hx he
  obtain ⟨e⟩ := hT _ _ hu hm _ hx he
  exact ⟨e,telescope e⟩

end HaefligerThurston.Diagram
