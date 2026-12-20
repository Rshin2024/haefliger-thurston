import Range.SVanish
import Range.SMask
import Range.SBottomPoints
import Range.SMakePull

/-! The root read is a Moore chain on each unsigned face separately. -/
noncomputable section
namespace HTRange.S
open FiniteTransport
open FiniteOrderTools.Placement.Linear
open FiniteOrderTools.AffinePlot (corner)

variable {n r k B : ℕ} {M : Marks} {g : Grid (k+1) n (r-1) B}
  {z : Seeds n r (k+1) M}

/-- A restricted face of the initial staircase depends only on the
    corresponding face of its seed. -/
private theorem root_read_eq (hg : g.Good) (s : Cell (k+1) B (k+1))
    (hs : s.V = stair (k+1)) (i : Fin (k+2))
    {x y : z.support} (hxy : (Y n r M Set.univ).pull x.val i.succAbove =
      (Y n r M Set.univ).pull y.val i.succAbove) (a : s.val.slots)
    (ha : ¬Disjoint (g.slot a.val) (g.K (s.val.slots ∩ {0}))) :
    readAt B (s.V ∘ i.succAbove) x.val a.val =
      readAt B (s.V ∘ i.succAbove) y.val a.val := by
  obtain ⟨t,ht,ht'⟩ := Set.not_disjoint_iff.mp ha
  have h0 : a.val = 0 :=
    (slot_mem_mask hg (s := s.val) (root_admissible (k+1) B) a.property ht).mp ht'
  have hv : ∀ j, point B (join B a.val ((s.V ∘ i.succAbove) j)) = corner (i.succAbove j) := by
    intro j
    rw [h0, zero_join, Function.comp_apply, hs, point_stair]
  exact (readAt_corner B _ x.val _ _ hv).trans
    (hxy.trans (readAt_corner B _ y.val _ _ hv).symm)

private theorem root_red (hg : g.Good) (s : Cell (k+1) B (k+1))
    (i : Fin (k+2)) (x : YObj n r M (g.K s.val.slots) (k+1)) :
    (zKeep n r M (root_split hg s.val)).linear
        (faceLin (Z n r M (g.K s.val.slots)) k i
          (Model.red (M := Z n r M (g.K s.val.slots)) (n := k+1) x.cls)) =
    Model.red (M := Z n r M (g.K s.val.slots)) (n := k)
      (((x.pull i.succAbove).restrict (root_split hg s.val)).incl
        (root_split hg s.val).sub).cls := by
  exact (congrArg (zKeep n r M (root_split hg s.val)).linear
      (faceLin_red (D := Z n r M (g.K s.val.slots)) i x.cls)).trans
    ((zKeep n r M (root_split hg s.val)).linear_red (n := k) (x.pull i.succAbove).cls)

theorem Bundle.label_root_face_of_places (b : Bundle g z) (hg : g.Good)
    (hz : Moore (Y n r M Set.univ) z) (s : Cell (k+1) B (k+1))
    (hs : s.V = stair (k+1)) (i : Fin (k+2))
    (hpl : ∀ x : z.support, g.Places s.val.slots
      (fun a => readAt B (s.V ∘ i.succAbove) x.val a.val) ((b.u s x).pull i.succAbove)) :
    faceLin (Z n r M (g.K s.val.slots)) k i
      ((zKeep n r M (root_split hg s.val)).linear (b.label s)) = 0 := by
  rw [faceLin_map]
  simp only [Bundle.label, map_sum, map_zsmul]
  refine hz.support_sum_eq_zero i.succAbove
    (fun h => by obtain ⟨j,hj⟩ := h i; exact Fin.succAbove_ne i j hj)
    (fun x => (zKeep n r M (root_split hg s.val)).linear
      (faceLin (Z n r M (g.K s.val.slots)) k i
        (Model.red (M := Z n r M (g.K s.val.slots)) (n := k+1) (b.u s x).cls))) ?_
  intro x y hxy
  have he := placed_marked_restrict_eq (root_split hg s.val) (hpl x) (hpl y)
    (root_read_eq (z := z) hg s hs i hxy)
  refine (root_red hg s i (b.u s x)).trans (Eq.trans ?_ (root_red hg s i (b.u s y)).symm)
  rw [he]

/-- On the root mask each individual face of the staircase chain vanishes. -/
theorem Bundle.label_root_face (b : Bundle g z) (hg : g.Good) (_hB : 2 ≤ B)
    (hz : Moore (Y n r M Set.univ) z) (s : Cell (k+1) B (k+1))
    (hs : s.V = stair (k+1)) (i : Fin (k+2)) :
    faceLin (Z n r M (g.K s.val.slots)) k i
      ((zKeep n r M (root_split hg s.val)).linear (b.label s)) = 0 :=
  b.label_root_face_of_places hg hz s hs i (fun x => b.places_pull hg s x i.succAbove)

end HTRange.S
