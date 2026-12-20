import Range.MCech
import Range.MErase

/-!
# A pair of representatives for a class in the kernel of exterior projection

Correct the initially lifted pair by horizontal boundaries until it is a
vertical cycle. The correction uses the full lower-degree hypotheses only.
-/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport

variable {n r p : ℕ} {M : Marks}

theorem lift_pair_cycle (low : Lower n r p)
    (z : (Y n r M Set.univ).A) (hz : z ∈ (Y n r M Set.univ).complex.cycles p)
    (hq : (q n r M Set.univ).linear z = 0) :
    ∃ v ∈ (N n r M Set.univ 2).complex.cycles p,
      (readOne n r M Set.univ).linear (hd n r M Set.univ 1 v) = z := by
  have hw := (writeOne n r M Set.univ).grade (n:=p) hz.1
  have h : hd n r M Set.univ 0 ((writeOne n r M Set.univ).linear z) = 0 := by
    rw [hd_writeOne, hq, map_zero]
  obtain ⟨w,hw',he⟩ := hd_exact hw h
  have hc : hd n r M Set.univ 1 ((N n r M Set.univ 2).d w) = 0 := by
    have hz' : (Y n r M Set.univ).d z = 0 := hz.2
    rw [hd_d, he, Model.Map.commute, hz', map_zero]
  obtain ⟨v,hv,eq⟩ := (cechRows n r M Set.univ).lift (a:=1)
    (lower_variants low M) hw' hc
  refine ⟨v,hv,?_⟩
  change hd n r M Set.univ 1 v = hd n r M Set.univ 1 w at eq
  rw [eq,he,readOne_writeOne]

theorem pair_to_bound {U : Set (E n)} {v : (N n r M U 2).A}
    (hv : v ∈ (N n r M U 2).complex.bounds p) :
    (readOne n r M U).linear (hd n r M U 1 v) ∈ (Y n r M U).complex.bounds p := by
  apply (readOne n r M U).chain.onBounds p
  obtain ⟨w,hw,he⟩ := hv
  exact ⟨_,hd_grade hw,(hd_d w).symm.trans (congrArg (hd n r M U 1) he)⟩


/-- Choose a graded lift of a boundary in the quotient, then project the
lift to retain activity on every block. -/
theorem adjust_active {U : Set (E n)} {z : (Y n r M U).A} (ha : Active z)
    (h : (q n r M U).linear z ∈ (Z n r M U).complex.bounds p) :
    ∃ w ∈ (Y n r M U).complex.bounds p, Active w ∧
      (q n r M U).linear (z - w) = 0 := by
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨c,hc,hc'⟩ := pair_q_onto (k:=p+1) hb
  have he' : (Z n r M U).d ((q n r M U).linear c) = (q n r M U).linear z := by
    rw [hc']
    exact he
  let u := P n r M U (allMarks M) c
  have hu : Active u := P_active _ (mem_allMarks M) _
  refine ⟨(Y n r M U).d u,⟨u,P_grade _ hc,rfl⟩,hu.d,?_⟩
  rw [map_sub,← Model.Map.commute]
  exact sub_eq_zero.mpr (q_P_boundary _ ha he').symm

end HTRange
