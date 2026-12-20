import FourierTowerProblem
/-!
# Choosing all successors from a local analytic estimate

The construction requires an admissible successor only at a valid
current state. No cutoffs or future high norms are part of the chosen
initial data. In particular actor smallness is supplied to the local
constructor as a consequence of the age count.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real AffinePlot.Sheets
open scoped Topology ContDiff
universe v

namespace Problem
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : Type v} {p : Bootstrap.Parameters}
  {N d k h A : ℕ} {α β θ δ : ℝ} {P : Problem ι D} {a : Bootstrap.Seed p D}

structure Start (P : Problem ι D) (a : Bootstrap.Seed p D)
    (A : ℕ) (α β θ δ : ℝ) : Prop where
  first : P.Input a A α 0 a.start
  time : Early p α β θ a.T₀
  budget : Budget A δ a.T₀

def Next (P : Problem ι D) (a : Bootstrap.Seed p D)
    (A h : ℕ) (α β θ δ : ℝ) := ∀ i s, (i=0 → s=a.start) →
  P.Input a A α i s → P.Low a h β θ δ i s → (a.view s).Ready i →
  ∃ y, a.Step i s y ∧ P.Output a A i s y

structure Path (P : Problem ι D) (a : Bootstrap.Seed p D) (A : ℕ) (α : ℝ) where
  stage : ℕ → Bootstrap.Stage D
  start : stage 0=a.start
  input : ∀ i, P.Input a A α i (stage i)
  step : ∀ i, P.Output a A i (stage i) (stage (i+1))
  bounds : (a.asTower stage start).LocalBounds

theorem construct (v : Margins ι p N d k h α β θ) (hd : 0<δ) (hu : δ≤1)
    (init : P.Start a A α β θ δ) (nextStep : P.Next a A h α β θ δ) :
    Nonempty (P.Path a A α) := by
  have e : ∀ i s, (i=0 → s=a.start) → P.Input a A α i s → (a.view s).Ready i →
      ∃ t, a.Step i s t ∧ P.Input a A α (i+1) t ∧ P.Output a A i s t := by
    intro i s hz valid ok
    have low := valid.prepare v hd hu init.budget init.time hz ok
    obtain ⟨t,hs,ht⟩ := nextStep i s hz valid low ok
    exact ⟨t,hs,valid.advance v ht,ht⟩
  obtain ⟨S,hS,hx,hb,_⟩ := a.build (P.Input a A α) (P.Output a A) init.first e
  exact ⟨S,hS,fun i => (hx i).1,fun i => (hx i).2,hb⟩

namespace Path
variable (ξ : P.Path a A α)

def tower := a.asTower ξ.stage ξ.start

def motions (i : ℕ) := P.motion i (ξ.stage i).payload (ξ.stage (i+1)).payload
def actors (i : ℕ) := P.old (ξ.stage i).payload
def inputs (i : ℕ) := P.tiny (ξ.stage i).payload

omit [DecidableEq ι] in
lemma ready (i : ℕ) : ξ.tower.Ready i := ξ.tower.all_ready ξ.bounds i

omit [DecidableEq ι] in
lemma high (i : ℕ) (g : Lifts ι) (hg : g ∈ ξ.motions i) (r : ℕ) (hr : p.r₀≤r) :
    torusGauge g r ≤ ξ.tower.upper i r :=
  ((ξ.step i).high g hg r hr).trans_eq ((a.sameAt ξ.stage ξ.start i).upper r).symm

omit [DecidableEq ι] in
lemma low (i : ℕ) (g : Lifts ι) (hg : g ∈ ξ.motions i) :
    torusGauge g 1 ≤ exp (-(ξ.tower.T i)/3) := (ξ.step i).low _ hg

omit [DecidableEq ι] in
lemma history (i j : ℕ) (g : Lifts ι)
    (hg : g ∈ P.history (ξ.stage i).payload j) : g ∈ ξ.motions j := by
  induction i with
  | zero => exact False.elim (Nat.not_lt_zero _ ((ξ.input 0).prior j g hg).1)
  | succ i ih =>
    rcases (ξ.step i).prior _ _ hg with u|⟨rfl,u⟩
    · exact ih u
    · exact u

omit [DecidableEq ι] in
lemma old (i : ℕ) (g : Lifts ι) (hg : g ∈ ξ.actors i) :
    ∃ l : List (Tagged ι), Limited A l ∧
      (∀ z ∈ l, z.1 < i ∧ z.2 ∈ ξ.motions z.1) ∧ (elements l).prod=g := by
  obtain ⟨w,hw,e⟩ := (ξ.input i).ages g hg
  exact ⟨_,hw.limit,fun z hz =>
    ⟨((ξ.input i).prior z.1 z.2 (hw.source z hz)).1,ξ.history _ _ _ (hw.source z hz)⟩,e⟩

omit [DecidableEq ι] in
lemma guarantee (i : ℕ) : P.valid i (ξ.stage i).payload ∧
    P.link i (ξ.stage i).payload (ξ.stage (i+1)).payload ∧
    (∀ g ∈ ξ.inputs i, torusGauge g 1 ≤ exp (-α*ξ.tower.T i)) :=
  ⟨(ξ.input i).valid,(ξ.step i).link,(ξ.input i).fine⟩

end Path
end Problem
end HaefligerThurston.Fourier.Tower
