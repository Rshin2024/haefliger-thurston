import ValuePlacement
import ValueIdentify

/-! The initial stations can have different discrete patterns.
Use their actual finite partition, keeping the original row weights. -/
noncomputable section
namespace HaefligerThurston.Paths.Batch.Scale
open Fourier Fourier.Tower Smooth
open Fourier.Vertical (Pattern)
open Receipt (Reindex)
open Placement.Linear (Relabel slots)
open scoped Classical Diagram
variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n h k : ℕ} {R : Gauge.Rates}
  {B : Batch τ L t R m a I} (s : B.Scale)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (P : ∀ U : Type, Receipt.Prior ι U F (n+1)) (e : Space ι ≃L[ℝ] ℝ × F)

open Placement.Linear (takeSet selected part includeSet)
open Fourier.Root (identified)

def rootWeight := s.take B.root B.root_inj.tendsto_cofinite

def rootSend := s.put B.root B.root_inj

variable (B)
def rootTag (i : I) := B.pattern (B.root i)
def portion (c : Pattern ι Q.d) := part (rootTag B) c

def plant (c : Pattern ι Q.d) (i : (portion B c)) : B.Piece 0 c :=
  ⟨B.root i.val,B.root_height _,i.property⟩

lemma plant_inj (c : Pattern ι Q.d) : Function.Injective (plant B c) :=
  fun _ _ h => Subtype.ext (B.root_inj (congrArg (B.index 0 c) h))

lemma plant_range (c : Pattern ι Q.d) (d : B.Piece 0 c) (h : d.val=B.root d.val.1) :
    d ∈ Set.range (plant B c) := by
  have a : B.pattern (B.root d.val.1) = c := (congrArg B.pattern h.symm).trans d.property.2
  exact ⟨⟨d.val.1,a⟩,Subtype.ext h.symm⟩

variable {B}

def rootRelabel (c : Pattern ι Q.d) :
    Relabel (Placement.Linear.selected s.rootWeight ((portion B c))) (s.pieceWeight 0 c) where
  slot := ⟨plant B c,plant_inj B c⟩
  bound := ⟨1,zero_lt_one,fun _ => by rw [one_mul];exact le_rfl⟩

def rootStage (c : Pattern ι Q.d) := Reindex.atIndex (B.sheet 0 c).stage (s.rootRelabel c).slot

lemma unrestricted (c : Pattern ι Q.d) (i : (portion B c)) : (s.rootStage c).axes i = ⊤ :=
  B.root_axes _

lemma no_cuts (c : Pattern ι Q.d) (i : (portion B c)) : (s.rootStage c).reserved = ∅ := by
  obtain ⟨j,h⟩ := i
  change B.pattern (B.root j) = c at h
  subst c
  exact B.root_empty j

end HaefligerThurston.Paths.Batch.Scale
