import FourierRootRecover
/-!
# The ordinary startup produces a genuine reduced cycle detected at the unique root slot
-/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open AffinePlot.Stairs
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tower.Light (inclusion)
variable {ι I J : Type} [Fintype ι] {n r m k b p : ℕ}
    {A W T δ : ℝ}

open Placement.Linear (ordinary linearMap slots family)
open Placement.Linear.Model (insert_block clean_block clean_d insert_bd baseCone_formula
  baseCone_block insert_extract extract_insert)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Tower
open Placement.Linear.Initial (homothety)

theorem ordinary_input (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) (h : n+1≤Fintype.card ι) (extra : ℕ)
    (x : AffinePlot.Chain (Space ι) (n+1)) (hx : differential n x=0)
    (ε : ℝ) (he : 0<ε) :
    ∃ (p : Bootstrap.Parameters) (Q : Tower.Round.Plan ι p) (τ : Tower.Trace Q Unit)
      (L : Tower.Levels τ.family) (t m b : ℕ) (R : Gauge.Rates)
      (B : Paths.Batch τ L t R m b Unit)
      (z : (ordinary (Space ι)).complex.cycles (n+1)),
      Q.d=n+1 ∧ R.small≤ε ∧ B.Good extra ∧
      B.compressedSeed (B.root ()) =
        readAt (homothety (Space ι) (-(L.ρ (Tower.start ()):ℝ))) z.val ∧
      (z.val∈(ordinary (Space ι)).complex.bounds (n+1) →
        ∃ y, Stairs.differential (n+1) y=x) := by
  obtain ⟨q,W,d,f⟩ := Paths.ordinary ι n h extra
  obtain ⟨R,m,w,B,e,g,u⟩ := f x hx ε he
  let a := w.sample.e
  let z := ordinaryCycle a
  refine ⟨q.parameters,q.plan,a.input.entry.trace,a.levels,_,_,m,R,B,z,d,e,g,?_,seed_bound a⟩
  have b := w.sample.e.input.origin.placed
  rw [←u] at b
  have k := B.root_ordinary () (Nat.succ_pos n) b
  rw [u,show B.outer ()=() from Subsingleton.elim _ _] at k
  exact k

theorem ordinary_reduction (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) (h : n+1≤Fintype.card ι) (extra : ℕ) (ε : ℝ) (he : 0<ε)
    (kill : ∀ (p : Bootstrap.Parameters) (Q : Tower.Round.Plan ι p) (τ : Tower.Trace Q Unit)
      (L : Tower.Levels τ.family) (t m b : ℕ) (R : Gauge.Rates)
      (B : Paths.Batch τ L t R m b Unit)
      (z : (ordinary (Space ι)).complex.cycles (n+1)),
      Q.d=n+1 → R.small≤ε → B.Good extra →
      B.compressedSeed (B.root ()) =
        readAt (homothety (Space ι) (-(L.ρ (Tower.start ()):ℝ))) z.val →
      z.val∈(ordinary (Space ι)).complex.bounds (n+1)) :
    Subsingleton ((ordinary (Space ι)).complex.H (n+1)) := by
  apply Placement.Linear.Model.exact_reduced
  intro x hx
  obtain ⟨p,Q,τ,L,t,m,b,R,B,z,d,e,g,c,w⟩ := ordinary_input ι n h extra x hx ε he
  exact w (kill p Q τ L t m b R B z d e g c)


end HaefligerThurston.Fourier.Root
