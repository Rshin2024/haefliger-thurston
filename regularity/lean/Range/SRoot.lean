import Range.SRootChart
import Range.LChart

/-! The inverse similarity recovers the entire finite reduced chain at the root. -/
noncomputable section
namespace HTRange.S
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n r p B : ℕ} {M : Marks} {C : ℝ} {g : Grid p n (r-1) B} {z : Seeds n r p M}

/-- Transport the ambient carrier by the inverse of the initial similarity. -/
def undoRoot (g : Grid p n (r-1) B) (M : Marks) :
    Model.Map (Z n r M Set.univ) (Z n r M Set.univ) :=
  zOpen M (rootEquiv g)

private theorem undoRoot_cell (b : Bundle g z) (hg : g.Good) (t : Cell p B p)
    (h : (0 : Addr p) ∈ t.val.slots) (ht : t.V = stair p)
    (x : z.support) (hx : Good C x.val) :
    (undoRoot g M).f
      ((zIncl n r M (Set.subset_univ _)).f
        ((zKeep n r M (root_split hg t.val)).f (b.u t x).cls)) =
      (q n r M Set.univ).f x.val := by
  let u := ((((b.u t x).restrict (root_split hg t.val)).incl
    (root_split hg t.val).sub).incl (Set.subset_univ _))
  obtain ⟨y, hy, he⟩ := zOpen_spec (rootEquiv g) u
  exact he.trans (congrArg YObj.cls (root_recovers b hg t h ht x hx y hy))

private theorem insert_eq_attached {L : Model} (z : L.C p) :
    L.insert p z = ∑ x ∈ z.support.attach, z x.val • Model.gen (M := L) (n := p) x.val := by
  rw [Model.insert, Finsupp.linearCombination_apply]
  exact (Finset.sum_attach _ _).symm

private theorem linear_reduce {L V W : Model}
    (f : Model.Map L V) (G : Model.Map V V) (i : Model.Map W V) (R : Model.Map W W)
    (z : L.C p) (x : z.support → W.obj p)
    (he : ∀ a : z.support, G.f (i.f (R.f (x a))) = f.f a.val) :
    G.linear (i.linear (R.linear (∑ a ∈ z.support.attach, z a.val • Model.red (x a)))) =
    f.linear (L.clean (L.insert p z)) := by
  rw [insert_eq_attached]
  simp only [map_sum, map_zsmul, Model.clean_gen, Model.Map.linear_red, he]

/-- Recovery takes place before passing to homology, also for repeated marked labels. -/
theorem undoRoot_eq (b : Bundle g z) (hg : g.Good) (t : Cell p B p)
    (h : (0 : Addr p) ∈ t.val.slots) (ht : t.V = stair p)
    (hz : ∀ x ∈ z.support, Good C x) :
    (undoRoot g M).linear ((zIncl n r M (Set.subset_univ _)).linear (rootLabel b hg t h)) =
    (q n r M Set.univ).linear ((Y n r M Set.univ).clean ((Y n r M Set.univ).insert p z)) := by
  exact linear_reduce (p := p) (q n r M Set.univ) (undoRoot g M)
    (zIncl n r M (Set.subset_univ _)) (zKeep n r M (root_split hg t.val)) z
    (fun x => (b.u t x).cls) (fun x => undoRoot_cell b hg t h ht x (hz _ x.property))

/-- The root class detects the original class, in every regularity. -/
theorem root_reflect_all (b : Bundle g z) (hg : g.Good) (t : Cell p B p)
    (h : (0 : Addr p) ∈ t.val.slots) (ht : t.V = stair p)
    (hz : ∀ x ∈ z.support, Good C x)
    (hb : (zIncl n r M (Set.subset_univ _)).linear (rootLabel b hg t h) ∈
      (Z n r M Set.univ).complex.bounds p) :
    (q n r M Set.univ).linear ((Y n r M Set.univ).clean ((Y n r M Set.univ).insert p z)) ∈
      (Z n r M Set.univ).complex.bounds p := by
  rw [← undoRoot_eq b hg t h ht hz]
  exact (undoRoot g M).chain.onBounds p hb

/-- The version used at positive regularity in the vanishing argument. -/
theorem root_reflect (_hr : 1 ≤ r) (b : Bundle g z) (hg : g.Good) (t : Cell p B p)
    (h : (0 : Addr p) ∈ t.val.slots) (ht : t.V = stair p)
    (hz : ∀ x ∈ z.support, Good C x)
    (hb : (zIncl n r M (Set.subset_univ _)).linear (rootLabel b hg t h) ∈
      (Z n r M Set.univ).complex.bounds p) :
    (q n r M Set.univ).linear ((Y n r M Set.univ).clean ((Y n r M Set.univ).insert p z)) ∈
      (Z n r M Set.univ).complex.bounds p :=
  root_reflect_all b hg t h ht hz hb

end HTRange.S
