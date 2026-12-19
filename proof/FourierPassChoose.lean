import FourierPassComplete
/-!
# Closing all numerical choices after a fixed input exponent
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


structure Solution (b : Phase.Frame ι) where
  parameters : Bootstrap.Parameters
  plan : Round.Plan ι parameters
  schedule : TorusJets.Schedule b plan.d
  path : Route schedule plan.precision
  estimates : Estimate path
  counts : Counts path

theorem choose {S : TorusJets.Schedule b q} (hq : 0<q) (read : Readout S)
    {β W₀ : ℝ} (hβ : (base S q:ℝ) < β) (hw : 0<W₀) :
    ∃ v : Solution b, v.plan.d=q ∧ v.plan.α=β ∧ v.plan.W₀=W₀ := by
  let p := q+1
  let D := Round.depth p q
  let g := max 2 (q+1)
  let Λ := (Round.widthExponent p (q+1) D:ℝ)
  let κ := 20*(1+Λ)+1
  have hd : 0≤Λ := Nat.cast_nonneg _
  have hκ : 20*(1+Λ)<κ := lt_add_one _
  obtain ⟨n,hn⟩ := choose_precision β κ
  obtain ⟨P,hP⟩ := Initial.enough W₀ (Initial.width g q) n
  let u := route hq read P
  let c := (u.coefficient:ℝ)
  let size := max (((p+1:ℕ):ℝ)^2) (u.number:ℝ)
  let z := Mix.program ι n p 0 (4^q)
  let C := ((u.prices 0).power:ℝ)
  let B := 100*(1+C+((n+2:ℕ):ℝ))
  obtain ⟨θ,W,_,hθ,_,make⟩ := Mix.feasible ι n p 0 u.ceiling p z D
    hβ (zero_lt_one : (0:ℝ)<1) hn hd hκ
  let charge := Round.widthCost p D (Round.slope ι n p z D) W W₀ c
  obtain ⟨t,ht,h₁,_,h₂,h₃,h₄⟩ := make C charge B (Nat.cast_nonneg _) (Round.cost_ge ..) le_rfl
  have hα : 2 ≤ β := by
    have he : (4:ℝ) ≤ base S q := by exact_mod_cast base_ge S q
    linarith
  let Q : Round.Plan ι t := {
    n := n
    p := p
    d := q
    h := u.ceiling
    D := D
    z := z
    α := β
    β := base S q
    θ := θ
    W := W
    W₀ := W₀
    count := q+1
    graph := g
    precision := P
    coef := c
    size := size
    raw := (u.prices 0).coef
    below := Nat.lt_succ_self _
    levels := le_rfl
    order := hα
    budget := ht
    recipe := Mix.recipe _ _ _ _ _
    initial := Nat.le_succ _
    globalPos := hw
    positive := Nat.cast_nonneg _
    rawOne := (u.prices 0).one
    two := le_max_left _ _
    vertices := le_max_left _ _
    tight := hP
    growth := h₄.ge
    reserve := h₃.ge }
  have fit : Fits (Q₀:=Q) (S:=S) u := ⟨le_rfl,le_rfl,hθ⟩
  have est : Estimate (Q₀:=Q) (S:=S) u := ⟨fit,h₂.ge,fun _ => le_rfl⟩
  have cnt : Counts (Q₀:=Q) (S:=S) u :=
    ⟨le_rfl,le_max_right _ _,le_rfl,le_max_right _ _⟩
  exact ⟨⟨t,Q,S,u,est,cnt⟩,rfl,rfl,rfl⟩

end HaefligerThurston.Fourier.Tower.Pass
