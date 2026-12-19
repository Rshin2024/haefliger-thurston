import PathsCollapsePointwise
import PathsMatchEnd
import FullSlotPacketBoundary
import ReindexValue

/-! Vertical blocks on each pattern and height. The original
station arrays remain the ambient coefficient modules. -/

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
variable (h : ℕ) (c : Pattern ι Q.d)

abbrev Piece := {d : B.Station // B.height d=h ∧ B.pattern d=c}

def index (d : B.Piece h c) : B.Station := d.val

lemma index_inj : Function.Injective (B.index h c) := fun _ _ e => Subtype.ext e

def into (d : B.Piece h c) : Slice B.height h := ⟨d.val,d.property.1⟩

lemma into_inj : Function.Injective (B.into h c) :=
  fun _ _ e => Subtype.ext (congrArg (fun u : Slice B.height h => u.val) e)

def piecePacket := B.select (B.index h c) (B.index_inj h c).tendsto_cofinite

def sheet : Screen (B.piecePacket h c) (B.piecePacket h c).key where
  name := c
  eligible := (B.piecePacket h c).certified
  common d := d.property.2

lemma piece_height (d : B.Piece h c) : h=c.height.val :=
  d.property.1.symm.trans (congrArg (fun p : Pattern ι Q.d => p.height.val) d.property.2)

abbrev Part (ι : Type) [Fintype ι] := (FiniteSlot.model (Space ι)).A
abbrev Sections (h : ℕ) (ι : Type) [Fintype ι] (H : U → ℕ) := Slice H h → Part ι

def restrict : Sections h ι B.height →+ (B.Piece h c → Part ι) where
  toFun x := x ∘ B.into h c
  map_zero' := rfl
  map_add' _ _ := rfl

def collect (x : ∀ c, B.Piece h c → Part ι) : Sections h ι B.height :=
  fun d => x (B.pattern d.val) ⟨d.val,d.property,rfl⟩

lemma restrict_collect (x : ∀ c, B.Piece h c → Part ι) :
    B.restrict h c (B.collect h x)=x c := by
  funext u
  obtain ⟨d,g,e⟩ := u
  subst c;rfl

lemma restrict_ext {x y : Sections h ι B.height}
    (e : ∀ c, B.restrict h c x=B.restrict h c y) : x=y :=
  funext fun d => congrFun (e (B.pattern d.val)) ⟨d.val,d.property,rfl⟩

namespace Scale
variable {B} (s : B.Scale) (h : ℕ) (c : Pattern ι Q.d)

def pieceWeight := s.take (B.index h c) (B.index_inj h c).tendsto_cofinite

def pieceRelabel : Placement.Linear.Relabel (s.pieceWeight h c) s.weight :=
  s.put (B.index h c) (B.index_inj h c)

abbrev group : Assembly.Complex (B.Piece h c → Part ι) :=
  ((B.sheet h c).stage.signedSlots (s.pieceWeight h c)).Q

lemma group_d (x : B.Piece h c → Part ι) (i : B.Piece h c) :
    (s.group h c).d x i = (FiniteSlot.model (Space ι)).d (x i) := rfl

def grade (n : ℕ) : AddSubgroup (Sections h ι B.height) where
  carrier := {x | ∀ c, B.restrict h c x ∈ (s.group h c).chain n}
  zero_mem' := fun c => by rw [map_zero];exact AddSubgroup.zero_mem _
  add_mem' a b c := by rw [map_add];exact AddSubgroup.add_mem _ (a c) (b c)
  neg_mem' a c := by rw [map_neg];exact AddSubgroup.neg_mem _ (a c)

def V : Assembly.Complex (Sections h ι B.height) where
  chain := s.grade h
  d := Assembly.coord (fun _ => (FiniteSlot.model (Space ι)).d)
  down n x hx c := (s.group h c).down n _ (hx c)
  sq n x hx := B.restrict_ext h (fun c => by rw [map_zero];exact (s.group h c).sq n _ (hx c))

lemma pointwise : Collapse.Pointwise B.height s.V (FiniteSlot.model (Space ι)).d :=
  fun _ _ _ => rfl

def project : Assembly.ChainMap (s.V h) (s.group h c) where
  f := B.restrict h c
  grade _ _ hx := hx c
  commute _ _ _ := rfl

lemma condition {x : Sections h ι B.height} :
    x ∈ (s.V h).chain n ↔ ∀ c, B.restrict h c x ∈ (s.group h c).chain n :=
  Iff.rfl

end Scale
end HaefligerThurston.Paths.Batch
