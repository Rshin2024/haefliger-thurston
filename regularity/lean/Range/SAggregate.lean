import Range.SIncoming

/-! # Regrouping the finite signed contributions on the actual partition -/
noncomputable section
namespace HTRange.S.Bundle
open scoped Classical
open FiniteTransport

variable {n d p B : ℕ} {g : Grid p n d B} {M : Marks}
    {z : Seeds n (d+1) p M} (b : Bundle g z)
    {hg : g.Good} {hB : 0 < B} (A : Masks hg hB)

theorem contribution_part (s : Cell p B (p+1)) (i : Fin (p+2))
    (t : Cell p B p) (j : A.ι t.val) (a : Addr p)
    (ha : a ∈ t.val.slots) (hs : g.slot a ⊆ (A.P t.val).part j) :
    (zKeep n (d+1) M ((A.P t.val).split j)).linear
      (sendTo (Space (r := d+1) g M) (s.facet hB i) (b.contribution A s i) t) =
      (if incident hB s i t a then (-1:ℤ)^i.val * weight s else 0) •
        (zKeep n (d+1) M ((A.P t.val).split j)).linear (b.label t) := by
  by_cases he : s.facet hB i = t
  · subst t
    rw [sendTo_self, b.contribution_eq A, map_zsmul]
    let f := s.facetArrow hB i
    have h := part_image hg hB f ((f.chart hB hg).f ()) ha hs
      (image_region A f) (f.chart_image hB hg)
    by_cases him : a ∈ f.map '' s.val.slots
    · have hi : incident hB s i (s.facet hB i) a := ⟨rfl,him⟩
      rw [ite_eq_left hi, keep_nested _ _ (h.1 him)]
    · have hi : ¬incident hB s i (s.facet hB i) a := fun e => him e.2
      rw [ite_eq_right hi, zero_smul, keep_apart _ _ (h.2 him) (b.label_grade _), smul_zero]
  · have hi : ¬incident hB s i t a := fun e => he e.1
    rw [ite_eq_right hi, zero_smul, sendTo_ne _ _ _ _ he, map_zero]


theorem incoming_part (t : Cell p B p) (j : A.ι t.val) (a : Addr p)
    (ha : a ∈ t.val.slots) (hs : g.slot a ⊆ (A.P t.val).part j) :
    (zKeep n (d+1) M ((A.P t.val).split j)).linear (incoming (diagram A M) b.top t) =
      incidence hB t a • (zKeep n (d+1) M ((A.P t.val).split j)).linear (b.label t) := by
  change (zKeep n (d+1) M ((A.P t.val).split j)).linear
    (collect hB (Space (r := d+1) g M) (b.contribution A) t) = _
  simp only [collect, map_sum, incidence, Finset.sum_smul]
  exact Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun i _ => b.contribution_part A s i t j a ha hs

theorem aggregate (hp : 0 < p) (hb : 2 ≤ B) (hz : Moore (Y n (d+1) M Set.univ) z)
    (t : Cell p B p) :
    @Sub.sub ((diagram A M).D t.val).A _ (incoming (diagram A M) b.top t)
      (b.lower hg hb t) ∈ (diagram A M).mixed t.val := by
  intro j
  obtain ⟨a,ha,hs,h⟩ := b.atomic_identity hg hp hb hz t
    (A.realized t.val) (A.region t.val) j
  change ((A.P t.val).keep (d+1) M {j}).linear
    (@Sub.sub (Z n (d+1) M (g.K t.val.slots)).A _
      (incoming (diagram A M) b.top t) (b.lower hg hb t)) = 0
  rw [Partition.keep_singleton]
  exact (map_sub (zKeep n (d+1) M ((A.P t.val).split j)).linear
    (incoming (diagram A M) b.top t) (b.lower hg hb t)).trans
      (sub_eq_zero.mpr ((b.incoming_part A t j a ha hs).trans h))

end HTRange.S.Bundle
