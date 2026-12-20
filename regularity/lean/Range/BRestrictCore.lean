import Range.BPatch
import Range.MTypes

/-! Restriction of marked plots and their exterior equivalence classes. -/
noncomputable section
namespace HTRange
open FiniteTransport Equiv

variable {n r k : ℕ} {M : Marks} {U W : Set (E n)}

namespace YObj

private theorem moved_piece {b : ℕ} (x : XObj n r U k) (y : Fin b → XObj n r U k)
    (h : Split U W) :
    moved (x.restrict h) (fun l => (y l).restrict h) = moved x y ∩ W := by
  ext a
  constructor
  · rintro ⟨l,s,he⟩
    have ha : a ∈ W := by
      by_contra hz
      exact he (((y l).restrict_out h s hz).trans (x.restrict_out h s hz).symm)
    refine ⟨⟨l,s,?_⟩,ha⟩
    rw [← (y l).restrict_in h s ha, ← x.restrict_in h s ha]
    exact he
  · rintro ⟨⟨l,s,he⟩,ha⟩
    refine ⟨l,s,?_⟩
    rw [(y l).restrict_in h s ha, x.restrict_in h s ha]
    exact he

def restrict (x : YObj n r M U k) (h : Split U W) : YObj n r M W k where
  base := x.base.restrict h
  entry i l := (x.entry i l).restrict h
  disjoint := by
    intro i j hij
    rw [moved_piece, moved_piece]
    exact (x.disjoint hij).mono Set.inter_subset_left Set.inter_subset_left

theorem restrict_base (x : YObj n r M U k) (h : Split U W) :
    (x.restrict h).base = x.base.restrict h := rfl

theorem restrict_entry (x : YObj n r M U k) (h : Split U W)
    (i : M.B) (l : Fin (M.len i)) :
    (x.restrict h).entry i l = (x.entry i l).restrict h := rfl

theorem restrict_active (x : YObj n r M U k) (h : Split U W) (i : M.B) :
    (x.restrict h).active i = x.active i ∩ W :=
  moved_piece x.base (x.entry i) h

theorem restrict_allActive (x : YObj n r M U k) (h : Split U W) :
    (x.restrict h).allActive = x.allActive ∩ W := by
  ext a
  change (∃ i, a ∈ (x.restrict h).active i) ↔ (∃ i, a ∈ x.active i) ∧ a ∈ W
  simp only [restrict_active, Set.mem_inter_iff, exists_and_right]

theorem restrict_w_in (x : YObj n r M U k) (h : Split U W)
    (i : M.B) (l : Fin (M.len i)) (s : Δ k) {a : E n} (ha : a ∈ W) :
    (x.restrict h).w i l s a = x.w i l s a := by
  have hm : x.w i l s a ∈ W := by
    apply (x.base.mem_split h s _).mp
    rw [w_apply]
    exact ((x.entry i l).mem_split h s a).mpr ha
  apply ((x.restrict h).base.val.val s).injective
  rw [w_apply, restrict_base, restrict_entry, XObj.restrict_in _ h s ha,
    XObj.restrict_in _ h s hm, w_apply]

theorem restrict_w_out (x : YObj n r M U k) (h : Split U W)
    (i : M.B) (l : Fin (M.len i)) (s : Δ k) {a : E n} (ha : a ∉ W) :
    (x.restrict h).w i l s a = a := by
  apply ((x.restrict h).base.val.val s).injective
  rw [w_apply, restrict_base, restrict_entry, XObj.restrict_out _ h s ha,
    XObj.restrict_out _ h s ha]

theorem Same.restrict {x y : YObj n r M U k} (hxy : x.Same y) (h : Split U W) :
    (x.restrict h).Same (y.restrict h) := by
  constructor
  · intro i l s
    apply Equiv.ext
    intro a
    by_cases ha : a ∈ W
    · rw [x.restrict_w_in h i l s ha, y.restrict_w_in h i l s ha, hxy.1]
    · rw [x.restrict_w_out h i l s ha, y.restrict_w_out h i l s ha]
  · intro s a ha
    rw [restrict_allActive] at ha
    rw [restrict_base, restrict_base, XObj.restrict_in _ h s ha.2,
      XObj.restrict_in _ h s ha.2]
    exact hxy.2 s ha.1

end YObj

def ZObj.restrict (x : ZObj n r M U k) (h : Split U W) : ZObj n r M W k :=
  Quotient.map (fun y => y.restrict h) (fun _ _ he => YObj.Same.restrict he h) x

end HTRange
