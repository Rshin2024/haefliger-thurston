import Range.SVanishSide
import Range.SMaskImage
import Range.SCountRoot
import Range.SRegroup
import Range.SRootDef
import Range.BKeep

/-! # The target mask of the entire weighted simultaneous label -/
noncomputable section
namespace HTRange.S
open FiniteTransport

variable {n r p k B : ℕ} {M : Marks}

theorem keep_nested {U A T : Set (E n)} (hA : Split U A) (hT : Split U T)
    (h : A ⊆ T) (x : (Z n r M U).A) :
    (zKeep n r M hA).linear ((zKeep n r M hT).linear x) =
    (zKeep n r M hA).linear x :=
  zKeep_inter_linear hA hT hA (Set.inter_eq_self_of_subset_left h).symm x

theorem keep_apart {U A T : Set (E n)} (hA : Split U A) (hT : Split U T)
    (h : Disjoint A T) {x : (Z n r M U).A} (hx : x ∈ (Z n r M U).grade k) :
    (zKeep n r M hA).linear ((zKeep n r M hT).linear x) = 0 := by
  rw [zKeep_inter_linear hA hT (Split.empty U) (Set.disjoint_iff_inter_eq_empty.mp h).symm]
  exact zKeep_empty_linear _ rfl hx

private theorem ofFn_cell (t : Cell p B k) (a : Addr p) :
    (List.ofFn fun v => join B a (t.V v)) =
    (List.ofFn fun v => join B a (t.val.V v)) := by
  rcases t with ⟨t,rfl⟩
  rfl

abbrev Space (g : Grid p n (r-1) B) (M : Marks) (t : Cell p B p) :=
  (Z n r M (g.K t.val.slots)).A


namespace Bundle

variable {g : Grid p n (r-1) B} {z : Seeds n r p M} (b : Bundle g z)

def lower (hg : g.Good) (hB : 2 ≤ B) (t : Cell p B p) : Space (r := r) g M t :=
  sendTo (Space (r := r) g M) (stair_shape p B hB)
    (rootLabel b hg _ (stair_mem p B hB)) t

theorem lower_other (hg : g.Good) (hB : 2 ≤ B) (t : Cell p B p)
    {A : Set (E n)} (hA : Split (g.K t.val.slots) A)
    (h : Disjoint A (g.K (t.val.slots ∩ {0}))) :
    (zKeep n r M hA).linear (b.lower hg hB t) = 0 := by
  unfold lower
  by_cases ht : stair_shape p B hB = t
  · subst t
    rw [sendTo_self]
    exact keep_apart hA (root_split hg _) h (b.label_grade _)
  · rw [sendTo_ne _ _ _ _ ht,map_zero]

theorem atomic_identity (hg : g.Good) (hp : 0 < p) (hB : 2 ≤ B)
    (hz : Moore (Y n r M Set.univ) z) (t : Cell p B p)
    {ι : Type} {P : Partition (g.K t.val.slots) ι} (hr : P.Realized)
    (htests : ∀ A ∈ sTests g t.val, ∃ W, P.region W = A) (j : ι) :
    ∃ a ∈ t.val.slots, g.slot a ⊆ P.part j ∧
      incidence (by omega) t a • (zKeep n r M (P.split j)).linear (b.label t) =
        (zKeep n r M (P.split j)).linear (b.lower hg hB t) := by
  obtain ⟨a,ha,hs,hr',hout⟩ := part_classify hg (by omega) hr htests j
  refine ⟨a,ha,hs,?_⟩

  by_cases hpair : a = 0 ∧ stair_shape p B hB = t
  · rcases hpair with ⟨rfl, rfl⟩
    have he := (hr'.resolve_right fun h => h.1 rfl).2
    have hsub : P.part j ⊆ g.K ((stair_shape p B hB).val.slots ∩ {0}) := by
      rw [he, root_slot g ha]
    rw [incidence_root hp hB, one_smul, lower, sendTo_self, rootLabel,
      keep_nested _ _ hsub]
  have hzero : (zKeep n r M (P.split j)).linear (b.lower hg hB t) = 0 := by
    rcases hr' with hr0 | hr0
    · rw [lower, sendTo_ne _ _ _ _ (fun h => hpair ⟨hr0.1,h⟩),map_zero]
    · exact b.lower_other hg hB t (P.split j) hr0.2
  rw [hzero]
  by_cases he : Outside B (List.ofFn (vertices t a))
  · unfold vertices at he
    rw [ofFn_cell t a] at he
    obtain ⟨i,e,he',hu⟩ := hout he
    rw [b.label_vanish_sideSet hg hB hz t (P.split j) i e he' hu, smul_zero]
  by_cases hi : incidence (show 0 < B by omega) t a = 0
  · rw [hi, zero_smul]
  obtain ⟨h0,hs'⟩ := incidence_support hp hB t a he hi
  obtain ⟨c,hc⟩ := hs'.resolve_left (fun h => hpair ⟨h0,h.symm⟩)
  have hh := (hr'.resolve_right fun h => h.1 h0).2
  rw [b.label_vanish_zeroSlot hg hp hz t (P.split j) hh.subset c hc, smul_zero]

end Bundle
end HTRange.S

