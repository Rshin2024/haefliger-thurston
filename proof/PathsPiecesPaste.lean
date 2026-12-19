import PathsPiecesLane

/-! Exact inclusions of single patterns and matching endpoints
back into the full vertical slice. -/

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

def paste : (B.Piece h c → Part ι) →+ Sections h ι B.height where
  toFun z d := if e : B.pattern d.val=c then z ⟨d.val,d.property,e⟩ else 0
  map_zero' := by funext d;simp
  map_add' _ _ := by funext d;simp;split <;> simp

lemma paste_at (z : B.Piece h c → Part ι) (d : Slice B.height h) (e : B.pattern d.val=c) :
    B.paste h c z d = z ⟨d.val,d.property,e⟩ := dite_eq_left e

lemma paste_else (z : B.Piece h c → Part ι) (d : Slice B.height h) (e : B.pattern d.val≠c) :
    B.paste h c z d=0 := dite_eq_right e

lemma restrict_paste (z : B.Piece h c → Part ι) : B.restrict h c (B.paste h c z) = z :=
  funext fun d => B.paste_at _ _ z (B.into h c d) d.property.2

lemma restrict_other {r : Pattern ι Q.d} (z : B.Piece h c → Part ι) (v : r≠c) :
    B.restrict h r (B.paste h c z)=0 :=
  funext fun d => B.paste_else _ _ z (B.into h r d) (fun e => v (d.property.2.symm.trans e))

namespace Scale
variable {B} (s : B.Scale) (h : ℕ) (c : Pattern ι Q.d)

def assemble : Assembly.ChainMap (s.group h c) (s.V h) where
  f := B.paste h c
  grade n z hz r := by
    by_cases a : r=c
    · subst r;rw [B.restrict_paste];exact hz
    rw [B.restrict_other _ _ _ a];exact AddSubgroup.zero_mem _
  commute n z hz := by
    funext d
    rw [s.pointwise]
    by_cases a : B.pattern d.val=c
    · rw [B.paste_at _ _ _ _ a,B.paste_at _ _ _ _ a];rfl
    rw [B.paste_else _ _ _ _ a,B.paste_else _ _ _ _ a,map_zero]

variable (j : Color ι Q.d m) {h k : ℕ} (x : startRank j=h) (y : finishRank j=k)

def returnMap : Assembly.ChainMap (s.sourceGroup j) (s.V h) :=
  (s.assemble h (startTag j)).comp (s.returnLane j x)

def writeMap : Assembly.ChainMap (s.targetGroup j) (s.V k) :=
  (s.assemble k (finishTag j)).comp (s.writeLane j y)

lemma return_hit (z : B.Lane j → Part ι) (i : B.Lane j) :
    (s.returnMap j x).f z ⟨B.fromLane j i,(B.source_height j i).trans x⟩ = z i := by
  change B.paste _ _ ((s.returnLane j x).f z) _ = _
  rw [B.paste_at _ _ _ _ (B.source_pattern j i),s.return_eq]
  exact (s.sourceRelabel j x).zero_hit z i

lemma write_hit (z : B.Lane j → Part ι) (i : B.Lane j) :
    (s.writeMap j y).f z ⟨B.toLane j i,(B.target_height j i).trans y⟩ = z i := by
  change B.paste _ _ ((s.writeLane j y).f z) _ = _
  rw [B.paste_at _ _ _ _ (B.target_pattern j i),s.write_eq]
  exact (s.targetRelabel j y).zero_hit z i

lemma return_miss (z : B.Lane j → Part ι) {d : Slice B.height h}
    (e : d.val ∉ Set.range (B.fromLane j)) : (s.returnMap j x).f z d=0 := by
  change B.paste _ _ ((s.returnLane j x).f z) d = _
  by_cases v : B.pattern d.val=startTag j
  · rw [B.paste_at _ _ _ _ v,s.return_eq]
    apply (s.sourceRelabel j x).zero_miss
    rintro ⟨i,w⟩
    exact e ⟨i,congrArg (B.index _ _) w⟩
  exact B.paste_else _ _ _ _ v

lemma write_miss (z : B.Lane j → Part ι) {d : Slice B.height k}
    (e : d.val ∉ Set.range (B.toLane j)) : (s.writeMap j y).f z d=0 := by
  change B.paste _ _ ((s.writeLane j y).f z) d = _
  by_cases v : B.pattern d.val=finishTag j
  · rw [B.paste_at _ _ _ _ v,s.write_eq]
    apply (s.targetRelabel j y).zero_miss
    rintro ⟨i,w⟩
    exact e ⟨i,congrArg (B.index _ _) w⟩
  exact B.paste_else _ _ _ _ v

end Scale
end HaefligerThurston.Paths.Batch
