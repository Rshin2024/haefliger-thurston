import FourierVerticalAcross
import PathsMatch
/-!
# Every batch event gives a transition of singleton vertical objects
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

end HaefligerThurston.Fourier.Vertical

namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter Assembly
open Fourier.Vertical
open Receipt.Reindex (atIndex)
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)

def singletonStage (q : B.Station) : Stage ι Unit where
  N := finer Q.d (B.pattern q).level
  tag := (B.pattern q).drawn
  covers := retag_covers (B.pattern q).covers _
  flags := (B.pattern q).flags
  selected := fun _ => (B.pattern q).pinned _
  axes _ := B.packet.axisSpace q
  free _ := (B.packet.certified q).nonzero
  passive _ _ e j h := (B.packet.label q).coordinate ((B.packet.certified q).permitted e) j h
  index := Classical.choice inferInstance

lemma singleton_anchor (q : B.Station) :
    (B.singletonStage q).anchor=Graph.Color.first (B.packet.label q) := (B.pattern q).first_eq

lemma singleton_reserve (q : B.Station) :
    (B.singletonStage q).reserved=((B.packet.label q).reserved:Set ι) := rfl

lemma singleton_flags (q : B.Station) :
    (B.singletonStage q).flags={j | j∈B.flags q} := rfl

lemma singleton_gain (e : B.Event) :
    Vertical.allowance Q.d ≤ (B.singletonStage (B.src e)).gap-(B.singletonStage (B.dst e)).gap := by
  change _≤Slot.Boxes.width (finer _ (B.pattern (B.src e)).level)-
    Slot.Boxes.width (finer _ (B.pattern (B.dst e)).level)
  apply width_gain _ (Nat.sub_le _ _)
  change Q.d+1-B.height (B.src e) < Q.d+1-B.height (B.dst e)
  have b : B.height (B.src e) ≤ Q.d+1 := (B.packet.certified _).bound
  have v := B.gain_eq e
  omega

theorem singleton_link (e : B.Event) :
    Link (B.singletonStage (B.src e)) (B.singletonStage (B.dst e)) := by
  have t := B.packet.certified (B.src e)
  have d : (B.packet.label (B.src e)).Edge (B.packet.label (B.dst e)) := t.edge e.2.property
  refine ⟨fun _ => t.event_subspace e.2.property,?_,d.smaller,?_,?_,?_⟩
  · exact fun _ h => t.flags e.2.property h
  · intro j h
    rw [singleton_anchor,singleton_anchor]
    exact congrArg (Graph.center Q.d) (d.fixed j h)
  · intro j l w
    obtain ⟨m,k,a⟩ := retag_wall (σ:=(B.pattern (B.dst e)).tag) (k:=(B.pattern (B.dst e)).level)
      (j:=j) (l:=l) w
    have v : (j,m)∈(B.pattern (B.src e)).walls := d.included k
    exact ⟨raised (B.pattern (B.src e)).level m,⟨(j,m),v,rfl⟩,(center_raised _ _).trans a.symm⟩
  have a : 0<Vertical.allowance Q.d := div_pos (Slot.Boxes.width_pos _) (by positivity)
  exact sub_nonneg.mp (a.le.trans (B.singleton_gain e))

omit [DecidableEq ι] [Nonempty ι] in
private lemma same {X Y : Stage ι Unit}
    (s : (⟨X.N,X.tag⟩ : Σ k, Localize.Label ι k) = ⟨Y.N,Y.tag⟩)
    (f : X.flags=Y.flags) (g : X.axes=Y.axes) (e : X.index=Y.index) : X=Y := by
  cases X;cases Y
  dsimp only at s f g e
  cases s;cases f;cases g;cases e;rfl

variable (j : Color ι Q.d m) (i : B.Lane j)

lemma from_stage : atIndex (B.startScreen j).stage (fun _ : Unit => i) =
    B.singletonStage (B.fromLane j i) := by
  have e : B.pattern (B.fromLane j i)=(B.startScreen j).name :=
    congrArg Prod.fst (B.uniform j i)
  exact same (congrArg (fun p : Vertical.Pattern ι Q.d =>
    (⟨finer Q.d p.level,p.drawn⟩ : Σ k, Localize.Label ι k)) e.symm)
    (congrArg Vertical.Pattern.flags e.symm) rfl rfl

lemma to_stage : atIndex (B.finishScreen j).stage (fun _ : Unit => i) =
    B.singletonStage (B.toLane j i) := by
  have e : B.pattern (B.toLane j i)=(B.finishScreen j).name :=
    congrArg (fun z : Descriptor ι Q.d => z.2.1) (B.uniform j i)
  exact same (congrArg (fun p : Vertical.Pattern ι Q.d =>
    (⟨finer Q.d p.level,p.drawn⟩ : Σ k, Localize.Label ι k)) e.symm)
    (congrArg Vertical.Pattern.flags e.symm) rfl rfl

end HaefligerThurston.Paths.Batch
namespace HaefligerThurston.Fourier.Vertical


end HaefligerThurston.Fourier.Vertical
