import FourierTowerInput
/-!
# From an affordable tower state to the actual Wall contraction

The carrier, multiplication, contraction and labels are those already
constructed for the same clock. The initial analytic witnesses are no
longer hypotheses. Only coarse chart membership, symmetry, polynomial
costs of the raw letters and the combinatorial chain input are required.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples HaefligerThurston.Refinement.Tuples
open Center Center.StageData Start
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {p : Bootstrap.Parameters} {X : Bootstrap.Tower p}
  {i n k l K N d m : ℕ} {c : ℕ → ℝ} {U S : Set (Lifts ι)} {θ : ℝ} {V : Set (Space ι)}

structure Window (ι : Type) [Fintype ι] [DecidableEq ι] (p : Bootstrap.Parameters)
    (N d k : ℕ) (θ : ℝ) : Prop where
  precision : p.N = ((N+2:ℕ):ℝ)
  offset : Cut.offset ι 1 ≤ p.s
  radius : p.ε ≤ θ
  small : θ * horizon ι N d k 1 ≤ 1
  finite : Need 0 (-θ) p.gross 1 (p.r₀-1)

def RawPoint (X : Bootstrap.Tower p) (i K : ℕ) (θ : ℝ) (U : Set (Lifts ι))
    (V : Set (Space ι)) (g : Lifts ι) :=
  (∃ w : List (Lifts ι), (∀ f∈w, f∈U) ∧ w.length≤K ∧ w.prod=g) ∧
  Near (scale X i*allowance X i θ) (action g) id ∧ commutes V (action g)

namespace Window
variable (v : Window ι p N d k θ) (ok : X.Ready i)

def setup (V : Set (Space ι)) := schedule N ok v.radius V

include v ok

lemma admitted (a : Raw X i K c U) (h : ∀ g ∈ S, RawPoint X i K θ U V g)
    (ht : Paid 0 (-θ) (X.T 0) (p.r₀-1)) :
    ∀ g ∈ S, Start.Initial (v.setup ok V) 1 g := by
  intro g hg
  obtain ⟨⟨w,hw,hk,rfl⟩,hu,hs⟩ := h g hg
  exact a.entry hw hk ok v.radius v.precision v.offset v.finite
    (ht.mono (by linarith [v.radius,p.εpos]) (X.time_mono (Nat.zero_le _))) hu hs

theorem contraction (a : Raw X i K c U) (h : ∀ g ∈ S, RawPoint X i K θ U V g)
    (ht : Paid 0 (-θ) (X.T 0) (p.r₀-1)) (e : l<d)
    {z : (formalResolution ι (Tower.radius X i) N).index →₀ Normal (Actual ι)}
    (g : Terms (Start.Input (v.setup ok V) (torus ι) S
      ((formalResolution ι (Tower.radius X i) N).labels (prepare (v.setup ok V)) d) k l) m z) :
    let D := formalResolution ι (Tower.radius X i) N
    let π := torus ι
    let s := v.setup ok V
    let P := D.actual π s.t
    let C := D.actualCon π s.t
    let E := D.actualMark π s.t
    P.d (C.H z) + C.H (P.d z) = z - E.eps z • E.base ∧
    Terms ((prepare s).Spatial π (π.ρ '' S) (D.labels (prepare s) d) (afterD ι N d (k+1)) (l-1) 1)
      (m * Wall.Tuples.allowance (X.H i) (afterD ι N d (k+1))) (P.d z) ∧
    Terms ((prepare s).Spatial π (π.ρ '' S) (D.labels (prepare s) d)
      (k+1+homCost ι N d) (l+1) 1)
      (m * Wall.Tuples.allowance (X.H i) (k+1+homCost ι N d)) (C.H z) := by
  have he := one_step_contraction (v.setup ok V) S e g (v.admitted ok a h ht)
    (paid_clock X i v.small)
  have h₀ : ⌈(Tower.radius X i).val⌉₊ = X.H i := Nat.ceil_natCast _
  rwa [h₀] at he

end Window
end HaefligerThurston.Fourier.Tower
