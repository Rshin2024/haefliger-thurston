import PathsLaneLayout

/-! Restrictions of the top layer to arbitrary station subsets.
They are genuine chain maps on the signed projected complexes. -/

noncomputable section
namespace HaefligerThurston.Paths.Batch.Scale
open Fourier Fourier.Tower Smooth Sheets Filter
open Fourier.Vertical (Pattern Screen)
open Collapse (Slice)
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  {B : Batch τ L t R m a I} (s : B.Scale)
variable (h : ℕ) (S : Set B.Station)

lemma restrict_clip (c : Pattern ι Q.d) (z : Sections h ι B.height) :
    B.restrict h c (Assembly.clip (Subtype.val ⁻¹' S) z) =
      Assembly.clip ((B.index h c) ⁻¹' S) (B.restrict h c z) := by
  funext i
  change Assembly.clip _ z (B.into h c i) = _
  rw [Assembly.clip_apply,Assembly.clip_apply]
  rfl

def sliceMask : Assembly.ChainMap (s.V h) (s.V h) where
  f := Assembly.clip (Subtype.val ⁻¹' S)
  grade n z hz c := by
    rw [restrict_clip]
    exact ((B.sheet h c).stage.signedSlots (s.pieceWeight h c)).masked n (hz c) _
  commute _ z _ := by
    funext i
    rw [s.pointwise,Assembly.clip_apply,Assembly.clip_apply,s.pointwise]
    split
    · rfl
    exact map_zero _

lemma mask_at (z : Sections h ι B.height) (i : Slice B.height h) :
    (s.sliceMask h S).f z i=if i.val∈S then z i else 0 := by
  change Assembly.clip _ _ _ = _
  rw [Assembly.clip_apply]
  rfl

lemma mask_height (z : Sections h ι B.height) :
    (s.sliceMask h (B.heightSet h ∩ S)).f z=(s.sliceMask h S).f z := by
  funext d
  rw [s.mask_at,s.mask_at]
  split
  · rename_i u;exact (ite_eq_left u.2).symm
  rename_i u
  exact (ite_eq_right (fun e => u ⟨d.property,e⟩)).symm

lemma mask_lane (j : Color ι Q.d m) (x : startRank j=h) (z : Sections h ι B.height) :
    (s.sliceMask h (Set.range (B.fromLane j))).f z =
      (s.returnMap j x).f ((s.readLane j x).f z) := by
  funext d
  rw [s.mask_at]
  by_cases e : d.val ∈ Set.range (B.fromLane j)
  · obtain ⟨i,a⟩ := e
    have b : d=⟨B.fromLane j i,(B.source_height j i).trans x⟩ := Subtype.ext a.symm
    rw [ite_eq_left (show d.val ∈ Set.range (B.fromLane j) from ⟨_,a⟩),b,s.return_hit,s.read_at]
  rw [ite_eq_right e,s.return_miss j x _ e]

variable {G : Type} [AddCommGroup G]

def maskFamily (φ : (s.V h).H n →+ G) (x : (s.V h).cycles n) :
    Assembly.AdditiveFamily B.Station G where
  value T := φ ((s.V h).cls n ((s.sliceMask h T).cyc n x))
  empty := by
    have a : (s.sliceMask h ∅).cyc n x=0 := by
      apply Subtype.ext
      funext i
      change (s.sliceMask h ∅).f x.val i=0
      rw [s.mask_at,ite_eq_right (Set.notMem_empty _)]
    rw [a,map_zero,map_zero]
  add A T d := by
    have a : (s.sliceMask h (A ∪ T)).cyc n x =
        (s.sliceMask h A).cyc n x + (s.sliceMask h T).cyc n x := by
      apply Subtype.ext
      exact Assembly.clip_union (Disjoint.preimage Subtype.val d) _
    rw [a,map_add,map_add]

lemma maskFamily_at (φ : (s.V h).H n →+ G) (x : (s.V h).cycles n) :
    (s.maskFamily h φ x).value S=φ ((s.V h).cls n ((s.sliceMask h S).cyc n x)) := rfl

lemma maskFamily_height (φ : (s.V h).H n →+ G) (x : (s.V h).cycles n) :
    (s.maskFamily h φ x).value (B.heightSet h ∩ S)=(s.maskFamily h φ x).value S := by
  have a : (s.sliceMask h (B.heightSet h ∩ S)).cyc n x=(s.sliceMask h S).cyc n x :=
    Subtype.ext (s.mask_height h S x.val)
  rw [s.maskFamily_at,s.maskFamily_at,a]

end HaefligerThurston.Paths.Batch.Scale
