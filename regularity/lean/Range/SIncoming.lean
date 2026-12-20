import Range.SAtomic
import Range.SCopy
import Range.SAbstract
import Range.RSystem
import Range.BAtomData

/-! # The incoming facet sum on each realized atom -/
noncomputable section
namespace HTRange.S
open FiniteOrderTools.Placement.Linear
open scoped Classical

variable {n d p B : ℕ} {g : Grid p n d B} {M : Marks}

/-- No iteration of backwards cuts is involved. -/
abbrev Masks (hg : g.Good) (hB : 0 < B) :=
  AtomSystem (fun s : Shape p B => g.K s.slots) (sTests g)
    (fun {_ _} f => (f.chart hB hg).f ())

def masks (hg : g.Good) (hB : 0 < B) : Masks hg hB :=
  g.atomData hB hg (sTests g) (sTests_finite g) (sTests_split hg hB) (sTests_full g)

def diagram {hg : g.Good} {hB : 0 < B} (A : Masks hg hB) (M : Marks) :=
  R.system (Nat.succ_pos d) hB (g.arrowData hB hg) A M

namespace Bundle
variable {z : Seeds n (d+1) p M} (b : Bundle g z)
  {hg : g.Good} {hB : 0 < B} (A : Masks hg hB)

def top (s : Cell p B (p+1)) : (Z n (d+1) M (g.K s.val.slots)).A :=
  weight s • b.label s

theorem top_grade (s : Cell p B (p+1)) :
    b.top s ∈ (Z n (d+1) M (g.K s.val.slots)).grade (p+1) :=
  AddSubgroup.zsmul_mem _ (b.label_grade s) _


def contribution (s : Cell p B (p+1)) (i : Fin (p+2)) :
    Space (r := d+1) g M (s.facet hB i) :=
  (-1 : ℤ)^i.val • ((diagram A M).push (s.facetArrow hB i)).linear
    (faceLin (Z n (d+1) M (g.K s.val.slots)) p i (b.top s))

theorem contribution_eq (s : Cell p B (p+1)) (i : Fin (p+2)) :
    b.contribution A s i = ((-1:ℤ)^i.val * weight s) •
      (zKeep n (d+1) M ((s.facetArrow hB i).chart_split hB hg)).linear
        (b.label (s.facet hB i)) := by
  let f := s.facetArrow hB i
  have h := b.label_copy_of_chart (Nat.succ_pos d) hg s hB i (f.chart hB hg)
    (f.chart_mapsTo hB hg) (f.chart_split hB hg)
    (fun _ ha _ hx => f.chart_apply hB hg ha hx)
  change (-1 : ℤ)^i.val • (zChart (Nat.succ_pos d) M (f.chart hB hg)
    (f.chart_mapsTo hB hg)).linear
      (faceLin (Z n (d+1) M (g.K s.val.slots)) p i (b.top s)) = _
  rw [top, map_zsmul, map_zsmul, h, mul_smul]

theorem image_region {s t : Shape p B} (f : Arrow s t) :
    ∃ W, (A.P t).region W = (f.chart hB hg).f () '' g.K s.slots := by
  refine ⟨(A.refines f).imageMask Set.univ,?_⟩
  rw [(A.refines f).region_imageMask, Partition.region_univ]

end Bundle
end HTRange.S

