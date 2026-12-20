import PathsPiecesValue

/-! Each finite matching is a subfamily of one source piece and
one target piece. Both are read at the source weight, and are
extended into their original pieces by exact zero extensions. -/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter
open Fourier.Vertical (Pattern Screen)
open Collapse (Slice)
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)
open Placement.Linear (Relabel)
open Receipt (Reindex)

abbrev startTag (j : Color ι n m) := j.2.2.1
abbrev finishTag (j : Color ι n m) := j.2.2.2.1
abbrev startRank (j : Color ι n m) := (startTag j).height.val
abbrev finishRank (j : Color ι n m) := (finishTag j).height.val

variable (j : Color ι Q.d m) {h k : ℕ} (x : startRank j=h) (y : finishRank j=k)

def fromPiece (i : B.Lane j) : B.Piece h (startTag j) :=
  ⟨B.fromLane j i,(B.source_height j i).trans x,B.source_pattern j i⟩

def toPiece (i : B.Lane j) : B.Piece k (finishTag j) :=
  ⟨B.toLane j i,(B.target_height j i).trans y,B.target_pattern j i⟩

lemma fromPiece_inj : Function.Injective (B.fromPiece j x) :=
  fun _ _ e => B.fromLane_inj j (congrArg (B.index h _) e)

lemma toPiece_inj : Function.Injective (B.toPiece j y) :=
  fun _ _ e => B.toLane_inj j (congrArg (B.index k _) e)

lemma rank_gain (i : B.Lane j) : finishRank j + degree j + 1=startRank j := by
  rw [startRank,finishRank,startTag,finishTag,← B.source_height j i,← B.target_height j i,
    ← B.gain_lane j i]
  exact B.gain_eq _

lemma rank_gain_nonempty [w : Nonempty (B.Lane j)] :
    finishRank j + degree j + 1=startRank j := B.rank_gain j w.some

def insertFamily {U V : Type} {a : ThinArray.Weight U} {b : ThinArray.Weight V}
    (X : Fourier.Vertical.Stage ι V) (r : Relabel a b) :
    Assembly.ChainMap ((Reindex.atIndex X r.slot).signedSlots a).Q (X.signedSlots b).Q :=
  Reindex.signedMap X (Reindex.put_matches r (s:=r.slot) (t:=id) (fun _ => rfl))

lemma insertFamily_eq {U V : Type} {a : ThinArray.Weight U} {b : ThinArray.Weight V}
    (X : Fourier.Vertical.Stage ι V) (r : Relabel a b) (z : U → Part ι) :
    (insertFamily X r).f z=r.zeroExtend z := Reindex.put_act _ _

namespace Scale
variable {B} (s : B.Scale) (j : Color ι Q.d m) {h k : ℕ} (x : startRank j=h) (y : finishRank j=k)

def sourceRelabel : Relabel (s.startWeight j) (s.pieceWeight h (startTag j)) where
  slot := ⟨B.fromPiece j x,B.fromPiece_inj j x⟩
  bound := ⟨1,zero_lt_one,fun _ => by rw [one_mul];exact le_rfl⟩

def targetRelabel : Relabel (s.startWeight j) (s.pieceWeight k (finishTag j)) where
  slot := ⟨B.toPiece j y,B.toPiece_inj j y⟩
  bound := ⟨_,pow_pos (Weight.factor_pos (growth Q)) Q.d,fun i => (s.comparable_lane j i).2⟩

def entrance : Reindex (s.pieceWeight h (startTag j)) (s.startWeight j) :=
  Reindex.take _ (B.fromPiece j x) (B.fromPiece_inj j x).tendsto_cofinite

lemma enters : (s.entrance j x).Matches id (B.fromPiece j x) :=
  fun _ _ e => (Option.some.inj e).symm

lemma returns : (Reindex.put (s.sourceRelabel j x)).Matches (B.fromPiece j x) id :=
  Reindex.put_matches _ (fun _ => rfl)

lemma exits : (Reindex.put (s.targetRelabel j y)).Matches (B.toPiece j y) id :=
  Reindex.put_matches _ (fun _ => rfl)

abbrev sourceGroup := ((B.startScreen j).stage.signedSlots (s.startWeight j)).Q
abbrev targetGroup := ((B.finishScreen j).stage.signedSlots (s.startWeight j)).Q

def readLane : Assembly.ChainMap (s.V h) (s.sourceGroup j) :=
  (Reindex.signedMap (B.sheet h (startTag j)).stage (s.enters j x)).comp
    (s.project h (startTag j))

def returnLane : Assembly.ChainMap (s.sourceGroup j) (s.group h (startTag j)) :=
  insertFamily (B.sheet h (startTag j)).stage (s.sourceRelabel j x)

def writeLane : Assembly.ChainMap (s.targetGroup j) (s.group k (finishTag j)) :=
  insertFamily (B.sheet k (finishTag j)).stage (s.targetRelabel j y)

lemma read_at (z : Sections h ι B.height) (i : B.Lane j) :
    (s.readLane j x).f z i = z ⟨B.fromLane j i,(B.source_height j i).trans x⟩ := rfl

lemma return_eq (z : B.Lane j → Part ι) :
    (s.returnLane j x).f z=(s.sourceRelabel j x).zeroExtend z :=
  insertFamily_eq (B.sheet h (startTag j)).stage (s.sourceRelabel j x) z

lemma write_eq (z : B.Lane j → Part ι) :
    (s.writeLane j y).f z=(s.targetRelabel j y).zeroExtend z :=
  insertFamily_eq (B.sheet k (finishTag j)).stage (s.targetRelabel j y) z

end Scale
end HaefligerThurston.Paths.Batch
