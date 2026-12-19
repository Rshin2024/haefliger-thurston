import DevelopmentRetained
import DiagramProject

/-! The raised differential on all stations at once. Its horizontal
entries use exactly the same incidences and signed multiplicities
as the marked input array. -/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly Wall
open Development (principal)
open Diagram (vertical Orbit)
open Finsupp (single singleAddHom)
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)

abbrev Raised (ι : Type) [Fintype ι] := Orbit (principal ι)

def raisedAction (e : B.Event) : Raised ι →+ Raised ι :=
  (vertical (principal ι)).act (Development.lift ι ((Manual.letters ι).atom (B.symbol e)))

def raisedFire (e : B.Event) := B.amount e • B.raisedAction e

def raisedLeg : Leg B.Event B.Station (Raised ι) (Raised ι) where
  endpoint := B.dst
  act := B.raisedFire

lemma raised_finite : B.raisedLeg.FiniteAt Set.univ := B.leg_finite

def raisedCopies : (B.Station → Raised ι) →+ (B.Event → Raised ι) where
  toFun f e := f (B.src e)
  map_zero' := rfl
  map_add' _ _ := rfl

def raisedEvents := (B.raisedLeg.gather Set.univ).comp B.raisedCopies

def raisedDiagonal : (B.Station → Raised ι) →+ (B.Station → Raised ι) where
  toFun f d := sign _ (B.height d) ((vertical (principal ι)).d (f d))
  map_zero' := by funext d;simp
  map_add' _ _ := by funext d;simp

def raisedStep := B.raisedDiagonal + B.raisedEvents

lemma raised_step_apply (x : B.Station → Orbit (principal ι)) (d : B.Station) :
    B.raisedStep x d =
      sign _ (B.height d) ((vertical (principal ι)).d (x d)) +
        ∑ e ∈ B.incoming d, B.amount e • (vertical (principal ι)).act
          (Development.lift ι ((Manual.letters ι).atom (B.symbol e))) (x (B.src e)) := rfl

lemma raised_formula (x : B.Station → Raised ι) (d : B.Station) :
    B.raisedStep x d = sign _ (B.height d) ((vertical (principal ι)).d (x d)) +
        ∑ e ∈ B.incoming d, B.raisedFire e (x (B.src e)) := rfl

def raisedLane (j : Color ι Q.d m) :=
  (B.raisedLeg.gather (Set.univ ∩ Assembly.fiber B.color j)).comp B.raisedCopies

lemma raised_lane_apply (j : Color ι Q.d m) (f : B.Station → Raised ι) (i : B.Lane j) :
    B.raisedLane j f (B.toLane j i) =
      signed j • B.raisedAction i.val (f (B.fromLane j i)) := by
  refine (B.raisedLeg.reindex (B.raised_finite.mono Set.inter_subset_left)
    (B.partition.choose_spec j).2.1 (i:=i.val) ⟨trivial,i.property⟩ (B.raisedCopies f)).trans ?_
  rw [←B.signed_lane j i]
  rfl

lemma raised_lane_else (j : Color ι Q.d m) (f : B.Station → Raised ι)
    {d : B.Station} (h : d∉Set.range (B.toLane j)) :
    B.raisedLane j f d=0 := by
  rw [raisedLane,AddMonoidHom.comp_apply,Leg.gather_apply]
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨⟨_,a⟩,p⟩ := (B.raisedLeg.mem_inputs
    (B.raised_finite.mono Set.inter_subset_left) e d).mp he
  exact False.elim (h ⟨⟨e,a⟩,p⟩)

theorem raised_partition [Fintype (Color ι Q.d m)] (f : B.Station → Raised ι) :
    B.raisedEvents f = ∑ j : Color ι Q.d m, B.raisedLane j f :=
  B.raisedLeg.partition B.raised_finite B.color (B.raisedCopies f)

end HaefligerThurston.Paths.Batch
