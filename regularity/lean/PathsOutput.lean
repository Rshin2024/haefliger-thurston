import PathsWeightResult

/-!
# An actual corrected Fourier tower with its positioned filling

No choices of splittings or prism decompositions enter the input.
All index types and old coefficient groups are those of the supplied
tower output, even as the outer index varies.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Tower Smooth Sheets
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {ν : J} {t m a : ℕ} {R : Gauge.Rates}
  {x : Normal (Actual ι)}

structure Run (τ : Trace Q J) (L : Tower.Levels τ.family)
    (ν : J) (t : ℕ) (R : Gauge.Rates) (m a : ℕ) (x : Normal (Actual ι)) where
  source : Adjust.Output τ ν t R m a x
  paid : Adjust.stepCost ι Q.d + Paths.reserve Q.d ≤ t
  dimension : Q.d ≤ Fintype.card ι
  lift : Launch.Output source.chart source.flags (Adjust.stepCost ι Q.d) m
    (Adjust.price τ ν m a) paid (Adjust.levels τ L ν) dimension

namespace Run

theorem build (z : Adjust.Output τ ν t R m a x) (L : Tower.Levels τ.family)
    (v : Adjust.stepCost ι Q.d+Paths.reserve Q.d≤t) (h : Q.d≤Fintype.card ι) :
    Nonempty (Run τ L ν t R m a x) := by
  obtain ⟨u⟩ := z.launch.positioned v (Adjust.levels τ L ν) h
  exact ⟨z,v,h,u⟩

variable (Z : Run τ L ν t R m a x)

abbrev Key := Launch.KeyAt Z.source.matrix
abbrev Site := Launch.Site Z.source.matrix

def program :=
  Launch.program Z.source.chart Z.source.flags (Adjust.stepCost ι Q.d)
    Z.paid (Adjust.levels τ L ν) Z.dimension

def origin := Launch.first Z.source.chart (Adjust.levels τ L ν)

def initial := Paths.root (Manual.Symbol ι) Z.origin
  (focus ι (Diagram.orbit _ ((Diagram.Torus.style ι).lift x)))

theorem boundary : Z.program.boundary Z.lift.data = Pos.Stage.seed Z.initial := by
  have b := Z.lift.boundary
  rw [Launch.target,Z.source.value] at b
  exact b

theorem erasure : Pos.Stage.erase Z.lift.data =
    Launch.old Z.source.chart (Adjust.levels τ L ν) := Z.lift.erase

theorem width : Z.lift.limit = Count.total τ L m a ν := by
  have h : Launch.row Z.source.chart = fun i => Adjust.rowPrice τ ν i+1 := by
    funext i;rw [Launch.row,Z.source.rows]
  rw [Z.lift.limit_eq,Launch.baseCost,h]
  rfl

lemma count (i : ℕ) : (Z.lift.used i).card ≤ Count.total τ L m a ν i := by
  rw [← Z.width];exact Z.lift.count _

theorem incidence (u : Pos.Address) (S : Finset ℕ) :
    ∑ i ∈ S, ((Z.lift.used i).filter (fun q => u ∈ q.1)).card ≤
      Pos.Stage.globalBill (Launch.radius ι Q.d) (Launch.incidence ι Q.d m) := by
  rw [← Z.lift.radius_eq,← Z.lift.hits_eq]
  exact Z.lift.incidence _ _

structure Slot (Z : Run τ L ν t R m a x) where
  stage : ℕ
  key : Z.Key
  mem : key ∈ Z.lift.used stage

namespace Slot
variable {Z} (u : Z.Slot)

def value := Z.lift.value u.stage u.key
def owner := Launch.owner u.key
def label := Z.source.chart.label u.owner
def flags := Z.source.flags u.owner
def degree := Launch.degree u.key
def site := u.key.2.1
def depth := Launch.depth (Adjust.stepCost ι Q.d) u.key

lemma valid : Launch.Valid Z.source.chart Z.source.flags (Adjust.levels τ L ν) u.stage
    (Launch.radius ι Q.d) (Count.total τ L m a ν u.stage) u.key := by
  rw [← Z.lift.radius_eq,← Z.width]
  exact Z.lift.valid u.mem

lemma positives : u.key.1 ≠ [] := u.valid.tuple
lemma time : Z.source.matrix.stage u.owner = u.stage := u.valid.stage
lemma covers : u.label.Protected Set.univ := Z.source.covers u.owner
lemma reserved (i : ι) (h : i∈u.flags) : i∈u.label.reserved := Z.source.reserve _ _ h
lemma visible : Z.source.matrix.keep u.owner ↔ u.flags=[] := Z.source.visible _
lemma inherited : Adjust.ComesFrom τ ν u.stage u.label := by
  rw [← u.time];exact Z.source.inherited _
lemma level : u.depth≤t := Manual.level_bound Z.paid _
lemma kernel : memberOf u.flags u.value := Z.lift.kernel u.mem
lemma occupied : u.value ≠ 0 := (Z.lift.used_iff _ _).mp u.mem
lemma full_degree :
    u.key.1.length + (Manual.letters ι).wt u.key.2 + u.degree = Q.d+2 := by
  have a := u.valid.length
  have b := u.valid.height
  unfold degree Launch.degree Launch.remaining
  unfold Launch.remaining at b
  omega

theorem terms :
    Terms (Graph.Color.Saved Z.source.gate u.depth u.stage u.label.walls u.degree)
      (Launch.incidence ι Q.d m * Joint.size ι) u.value := by
  rw [← Z.lift.hits_eq]
  exact Z.lift.saved u.mem

end Slot
end Run
end HaefligerThurston.Paths
