import HigherRealRatTemplates
import PrefixPhaseTorus
import Mathlib.Analysis.Normed.Group.Quotient
import WeightedCEWindowTorus

/-!
# Metric charts for a flat torus

We use the quotient seminorm of Euclidean space by the integer span
of a basis. Its small balls lift isometrically around a chosen center.
The same lattice is used by the periodic flow construction.
-/

noncomputable section
namespace HaefligerThurston.TorusJets
open Smooth Prefix.Phase Set Metric

variable {ι : Type} [Fintype ι] (b : Frame ι)

abbrev Flat := Space ι ⧸ Lattice b
def π : Space ι →+ Flat b := QuotientAddGroup.mk' _

lemma continuous_π : Continuous (π b) := QuotientAddGroup.continuous_mk
lemma surj_π : Function.Surjective (π b) := QuotientAddGroup.mk'_surjective _

lemma π_add (v : Lattice b) (x : Space ι) : π b (v.val+x) = π b x := by
  rw [map_add,show π b v.val = 0 from (QuotientAddGroup.eq_zero_iff _).mpr v.property,zero_add]

lemma π_eq {x y : Space ι} : π b x = π b y ↔ x-y ∈ Lattice b :=
  QuotientAddGroup.eq_iff_sub_mem

lemma dist_π (x y : Space ι) : dist (π b x) (π b y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact QuotientAddGroup.norm_mk_le_norm

lemma lift_dist {a : Flat b} {c : Space ι} {r : ℝ} (h : dist a (π b c) < r) :
    ∃ y, π b y = a ∧ dist y c < r := by
  rw [dist_eq_norm,QuotientAddGroup.norm_lt_iff] at h
  obtain ⟨x,hx,e⟩ := h
  change π b x = a - π b c at hx
  exact ⟨x+c,by rw [map_add,hx,sub_add_cancel],by rw [dist_eq_norm,add_sub_cancel_right];exact e⟩

theorem compact : IsCompact (Set.univ : Set (Flat b)) := by
  have h := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure.image (continuous_π b)
  suffices π b '' closure (tile b) = univ by rw [← this]; exact h
  apply eq_univ_of_forall
  intro a
  obtain ⟨x,rfl⟩ := surj_π b a
  obtain ⟨v,hv,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  exact ⟨v.val+x,subset_closure hv,π_add b v x⟩

theorem spaced : ∃ r : ℝ, 0 < r ∧ ∀ x y, π b x = π b y → dist x y < 2*r → x = y := by
  obtain ⟨s,hs,h⟩ := isOpen_singleton_iff.mp (isOpen_discrete ({0} : Set (Lattice b)))
  refine ⟨s/2,by positivity,fun x y he hd => ?_⟩
  let v : Lattice b := ⟨x-y,(π_eq b).mp he⟩
  have hv : dist v 0 < s := by
    change dist (x-y) 0 < s
    rw [dist_zero_right,← dist_eq_norm]
    linarith
  exact sub_eq_zero.mp (congrArg Subtype.val (h v hv))

def rad := (spaced b).choose
lemma rad_pos : 0 < rad b := (spaced b).choose_spec.1

lemma unique_lift {x y c : Space ι} (he : π b x = π b y)
    (hx : dist x c < rad b) (hy : dist y c < rad b) : x = y :=
  (spaced b).choose_spec.2 _ _ he (by change dist x y < 2*rad b; linarith [dist_triangle_right x y c])

lemma small_dist {x c : Space ι} (hx : dist x c < rad b) :
    dist (π b x) (π b c) = dist x c := by
  apply le_antisymm (dist_π _ _ _)
  by_contra! h
  obtain ⟨y,hy,hd⟩ := lift_dist b h
  have he := unique_lift b hy (hd.trans hx) hx
  exact (ne_of_lt hd) (by rw [he])

lemma lift_closed {a : Flat b} {c : Space ι} {r : ℝ} (hr : r < rad b)
    (h : dist a (π b c) ≤ r) : ∃ y, π b y = a ∧ dist y c ≤ r := by
  obtain ⟨y,hy,hd⟩ := lift_dist b (h.trans_lt hr)
  exact ⟨y,hy,by rw [← small_dist b hd,hy];exact h⟩

end HaefligerThurston.TorusJets
