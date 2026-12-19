import PathsStation

/-!
# A finite matching partition of the full event system

One color fixes both disjoint endpoint ranks, both slit patterns,
the actor degree and the complete signed integer coefficient.
The cardinal of the color space depends only on the dimensions and
the original input width, never on a stage width.
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)

abbrev Descriptor (ι : Type) [Fintype ι] (d : ℕ) :=
  Vertical.Pattern ι d × Vertical.Pattern ι d × Fin (d+2) × Bool × Fin (Run.price ι d + 1)

def bound (ι : Type) [Fintype ι] (d m : ℕ) :=
  Run.multiplicity ι d m * Run.price ι d

abbrev Color (ι : Type) [Fintype ι] (d m : ℕ) :=
  Fin (bound ι d m+1) × Fin (bound ι d m+1) × Descriptor ι d

def pattern (v : B.Station) : Vertical.Pattern ι Q.d := Vertical.blueprint B.packet v

lemma gain_lt (e : B.Event) : B.gain e < Q.d+2 := by
  have t := B.gain_eq e
  have b : B.height (B.src e) ≤ Q.d+1 := (Run.member_eligible (B.src e).2.property).bound
  omega

def descriptor (e : B.Event) : Descriptor ι Q.d :=
  (B.pattern (B.src e),B.pattern (B.dst e),⟨B.gain e,B.gain_lt e⟩,decide (0≤B.amount e),
    ⟨(B.amount e).natAbs,Nat.lt_succ_of_le (B.amount_bound e)⟩)

lemma partition : ∃ c : B.Event → Color ι Q.d m, ∀ j,
    Set.InjOn B.src (Set.univ ∩ Assembly.fiber c j) ∧
    Set.InjOn B.dst (Set.univ ∩ Assembly.fiber c j) ∧
    ∀ x ∈ Set.univ ∩ Assembly.fiber c j, B.descriptor x = j.2.2 :=
  B.source_count.matchings B.src B.dst B.first B.first (fun _ _ => B.touches_first _)
    (fun e _ => B.retained e _ (B.touches_first _)) B.descriptor

def color := B.partition.choose

abbrev Lane (j : Color ι Q.d m) := {e : B.Event // B.color e = j}

variable (j : Color ι Q.d m)

lemma uniform (i : B.Lane j) : B.descriptor i.val = j.2.2 :=
  (B.partition.choose_spec j).2.2 i.val ⟨trivial,i.property⟩

def fromLane (i : B.Lane j) := B.src i.val
def toLane (i : B.Lane j) := B.dst i.val

lemma fromLane_inj : Function.Injective (B.fromLane j) :=
  fun x y e => Subtype.ext ((B.partition.choose_spec j).1
    ⟨trivial,x.property⟩ ⟨trivial,y.property⟩ e)

lemma toLane_inj : Function.Injective (B.toLane j) :=
  fun x y e => Subtype.ext ((B.partition.choose_spec j).2.1
    ⟨trivial,x.property⟩ ⟨trivial,y.property⟩ e)

def degree (j : Color ι n m) : ℕ := j.2.2.2.2.1.val

def signed (j : Color ι n m) : ℤ :=
  if j.2.2.2.2.2.1 then (j.2.2.2.2.2.2.val:ℤ) else -(j.2.2.2.2.2.2.val:ℤ)

lemma gain_lane (i : B.Lane j) : B.gain i.val = degree j :=
  congrArg (fun t : Descriptor ι Q.d => t.2.2.1.val) (B.uniform j i)

lemma signed_lane (i : B.Lane j) : B.amount i.val = signed j := by
  have a := congrArg (fun c : Descriptor ι Q.d => c.2.2.2.1) (B.uniform j i)
  have b := congrArg (fun c : Descriptor ι Q.d => c.2.2.2.2.val) (B.uniform j i)
  change decide (0 ≤ B.amount i.val) = _ at a
  change (B.amount i.val).natAbs = _ at b
  rw [signed,←a,←b]
  by_cases h : 0≤B.amount i.val
  · simp [h,abs_of_nonneg h]
  simp [h,abs_of_neg (lt_of_not_ge h)]

def startPacket := B.select (B.fromLane j) (B.fromLane_inj j).tendsto_cofinite
def finishPacket := B.select (B.toLane j) (B.toLane_inj j).tendsto_cofinite

def startScreen : Vertical.Screen (B.startPacket j) (B.startPacket j).key where
  name := j.2.2.1
  eligible := (B.startPacket j).certified
  common i := congrArg Prod.fst (B.uniform j i)

def finishScreen : Vertical.Screen (B.startPacket j) (B.finishPacket j).key where
  name := j.2.2.2.1
  eligible := (B.finishPacket j).certified
  common i := congrArg (fun c : Descriptor ι Q.d => c.2.1) (B.uniform j i)

def laneSymbol (i : B.Lane j) := B.symbol i.val

lemma lane_events (i : B.Lane j) :
    ((B.finishPacket j).key i,B.laneSymbol j i) ∈
      (((B.startPacket j).run i).events ((B.startPacket j).key i)).support := i.val.2.property

theorem actual_actor [Nonempty (B.Lane j)] (a : B.Good n) :
    ∃ (g : B.Lane j → AffinePlot.Point (degree j) → AffinePlot.Sheets.Lifts ι)
      (f : Vertical.Actor (B.startPacket j).weight (B.startScreen j).stage
        (B.finishScreen j).stage (degree j)),
      Offer.Presents (B.startPacket j) (B.finishPacket j).key (B.laneSymbol j) (degree j) g ∧
        f.g=Vertical.physical (B.startPacket j) (B.finishPacket j).key g ∧
        f.L=Vertical.ratioOf (B.startPacket j) (B.finishPacket j).key ∧ f.Placement :=
  Offer.physical_actor _ _ _ a.actors (B.lane_events j) (B.gain_lane j) _ _

end HaefligerThurston.Paths.Batch
