import Disproof.GClip
import FiniteDirect.FoldEndMove
import FiniteDirect.FoldEndGate
import FiniteDirect.StripSupport

/-! # Recovering a finite marked chain from two interior cuts

The compact parameter simplex gives an open set of horizontal spatial germs.
After intersecting these sets over the finite support, compactness of the
slab gives one margin valid for both ends of every supported simplex.
-/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip FiniteTransport.Box

private theorem endsSub {n : ℕ} (D : Slab n) (l u : ℝ) :
    FiniteTransport.Box.Sub (D.plain l u) (D.region l u True True ∅) := by
  refine ⟨fun _ h => h, ?_⟩
  rintro x ⟨hx,h|h|h|h⟩
  · exact ⟨hx,.inl h⟩
  · exact h.1.elim
  · exact h.1.elim
  · exact False.elim (Finset.notMem_empty _ h)

variable [FiniteDirect.Regularity]

/-- Forget the two active boundary conditions, preserving all passive walls. -/
def forgetEnds {n : ℕ} (D : Slab n) (l u : ℝ) :
    Strip.Map (obj (D.region l u True True ∅)) (obj (D.plain l u)) :=
  (endsSub D l u).map

private theorem shared_collar {n k : ℕ} (D : Slab n) {l u : ℝ} (hl : l < u)
    (s : Finset (Germ (D.region l u True True ∅) k)) :
    ∃ a b : ℝ, l < a ∧ a < b ∧ b < u ∧
      ∀ g ∈ s, ∀ x ∈ D.body l u, ¬(a < x D.r ∧ x D.r < b) → Fold.Clear g x := by
  obtain ⟨U,ho,hu,hclear⟩ := Fold.clear_all s
  obtain ⟨δ,hδ,hm⟩ := D.margin ho hu
  let w := min δ ((u-l)/3)
  have hw : 0 < w := lt_min hδ (by linarith)
  have hwδ : w ≤ δ := min_le_left _ _
  have hwu : w ≤ (u-l)/3 := min_le_right _ _
  refine ⟨l+w,u-w,by linarith,by linarith,by linarith,?_⟩
  intro g hg x hx he
  apply hclear g hg x
  by_contra hn
  have hd := hm x hx hn
  exact he ⟨by linarith [hd.2.1 trivial], by linarith [hd.2.2 trivial]⟩

/-- Two blank levels near the ends suffice to clip the forgotten chain
back to the original marked chain, with equality on integral chains. -/
theorem recover_clip {n k : ℕ} (D : Slab n) {l u : ℝ} (hl : l < u)
    (z : (obj (D.region l u True True ∅)).Ch k) :
    ∃ a b : ℝ, l < a ∧ a < b ∧ b < u ∧
      (gap (D.plain l u) D.r a).Support ((forgetEnds D l u).push k z) ∧
      (gap (D.plain l u) D.r b).Support ((forgetEnds D l u).push k z) ∧
      clip D l u a b k ((forgetEnds D l u).push k z) = z := by
  obtain ⟨a,b,hla,hab,hbu,hclear⟩ := shared_collar D (k := k) hl z.support
  have hblank (s : Germ (D.region l u True True ∅) k) (hs : s ∈ z.support)
      (t : ℝ) (ht : ¬(a < t ∧ t < b)) :
      Blank ((forgetEnds D l u).app s) D.r t := by
    intro p x hx he
    have h := hclear s hs x hx (by rw [he]; exact ht) p
    exact (((endsSub D l u).rep_eq s p x hx).and h).mono fun _ e => e.1.trans e.2
  have hsupp (t : ℝ) (ht : ¬(a < t ∧ t < b)) :
      (gap (D.plain l u) D.r t).Support ((forgetEnds D l u).push k z) := by
    classical
    intro y hy
    rw [Strip.Map.push_eq] at hy
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    exact hblank s hs t ht
  have ha : ¬(a < a ∧ a < b) := fun h => (lt_irrefl a) h.1
  have hb : ¬(a < b ∧ b < b) := fun h => (lt_irrefl b) h.2
  refine ⟨a,b,hla,hab,hbu,hsupp a ha,hsupp b hb,?_⟩
  apply Obj.on_support ((clip D l u a b k).comp ((forgetEnds D l u).push k)) LinearMap.id z
  intro s hs
  rw [LinearMap.comp_apply,Strip.Map.push_gen,LinearMap.id_apply]
  obtain ⟨t,hgen,ht⟩ := clip_gen D hla hab hbu ((forgetEnds D l u).app s)
    (hblank s hs a ha) (hblank s hs b hb)
  rw [hgen]
  apply congrArg (obj (D.region l u True True ∅)).gen
  apply (eq_iff t s).mpr
  intro p x hx
  by_cases h : a < x D.r ∧ x D.r < b
  · exact (((ht p x hx).1 h).and ((endsSub D l u).rep_eq s p x hx)).mono
      fun _ e => e.1.trans e.2
  · exact (((ht p x hx).2 h).and (hclear s hs x hx h p)).mono
      fun _ e => e.1.trans e.2.symm

end HTNegative.Reverse
