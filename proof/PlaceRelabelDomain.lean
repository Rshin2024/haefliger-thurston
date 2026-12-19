import PlaceRelabelMap

/-!
# A common chart domain for comparing two different windows

The smaller of the two radii still has controlled reciprocal. Every
class of the projected complex admits a simultaneous representative
on this domain, including at every finite exceptional slot.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Set Filter Real Refinement

variable {I J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {b : Weight J} {n p : ℕ} {r t : I → ℝ} {s : J → ℝ}

lemma Fits.mono {x : Simplex a ℝ E n} (h : Fits r x) (he : r ≤ t) : Fits t x := by
  intro i
  obtain ⟨c,hc,hr,hf⟩ := h i
  exact ⟨c,hc,hr.trans_le (he i),hf⟩

variable [FiniteDimensional ℝ E]

lemma region_mono (h : r ≤ t) (n : ℕ) : (region a E r).fit n ≤ (region a E t).fit n := by
  apply AddSubgroup.closure_mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx.mono h,rfl⟩

lemma ready (hr : Window a r) (low : Lower a ℝ E (p+1))
    (x : (slots a ℝ E).Q.H (p+1)) :
    ∃ v : (region a E r).C.cycles (p+1),
      (slots a ℝ E).Q.cls (p+1)
        ((slots a ℝ E).project.cyc (p+1) ((region a E r).incl.cyc (p+1) v)) = x := by
  obtain ⟨z,rfl⟩ := ((region_iso hr E p).trans (family_comparison low)).surjective x
  obtain ⟨v,rfl⟩ := (region a E r).C.cls_surj _ z
  exact ⟨v,rfl⟩

namespace Relabel

variable (f : Relabel a b)

def commonRadius (r : I → ℝ) (s : J → ℝ) (i : I) := min (r i) (s (f.slot i))

lemma window (hr : Window a r) (hs : Window b s) : Window a (f.commonRadius r s) := by
  refine ⟨fun i => lt_min (hr.positive i) (hs.positive _),?_⟩
  apply (hr.cost.add (f.cost hs.cost) (fun i => (a.positive i).le)).smaller
  intro i
  change 1 / min (r i) (s (f.slot i)) ≤ 1 / r i + 1 / s (f.slot i)
  rcases le_total (r i) (s (f.slot i)) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (one_div_nonneg.mpr (hs.positive _).le)
  rw [min_eq_right h]
  exact le_add_of_nonneg_left (one_div_nonneg.mpr (hr.positive _).le)

lemma left (r : I → ℝ) (s : J → ℝ) : f.commonRadius r s ≤ r := fun _ => min_le_left _ _

lemma right (r : I → ℝ) (s : J → ℝ) (i : I) :
    f.commonRadius r s i ≤ s (f.slot i) := min_le_right _ _

lemma send_grade (hs : Window b s) {z : (family a ℝ E).A}
    (hz : z ∈ (region a E (f.commonRadius r s)).fit n) :
    (f.simultaneous ℝ E).linear z ∈ (region b E s).fit n := by
  apply map_of_span _ hz
  rintro _ ⟨x,hx,rfl⟩
  rw [Model.Map.linear_red]
  exact AddSubgroup.subset_closure ⟨_,f.simplex_fits hs.positive (f.right _ _) hx,rfl⟩

def original (v : (region a E (f.commonRadius r s)).C.cycles n) : (region a E r).C.cycles n :=
  ⟨v.val,region_mono (f.left r s) n v.property.1,v.property.2⟩

def sent (hs : Window b s) (v : (region a E (f.commonRadius r s)).C.cycles n) :
    (region b E s).C.cycles n :=
  ⟨_,f.send_grade hs v.property.1,by
    change (family b ℝ E).d ((f.simultaneous ℝ E).linear v.val) = 0
    rw [Model.Map.commute,show (family a ℝ E).d v.val = 0 from v.property.2,map_zero]⟩

lemma project_sent (hs : Window b s) (v : (region a E (f.commonRadius r s)).C.cycles n) :
    (f.projected ℝ E).cyc n ((slots a ℝ E).project.cyc n
      ((region a E (f.commonRadius r s)).incl.cyc n v)) =
    (slots b ℝ E).project.cyc n ((region b E s).incl.cyc n (f.sent hs v)) :=
  Subtype.ext (f.read_formula ((region a E (f.commonRadius r s)).small n v.property.1)).symm

end Relabel
end HaefligerThurston.Placement.Linear
