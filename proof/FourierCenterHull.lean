import FourierCenterRectangle
/-!
# Set estimates for the rectangular hull and the Alexander–Whitney cut

The reference may be any vertex of the projected base set. The whole
initial block of central coefficients can be translated into a single
admissible cloud of the balanced tensor test.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n N k j : ℕ}
  {t h R B : ℝ} {S : Set (Space ι)}
  (b : UpperBlock ι H n) {A : Set (High ι H n)} {U : Set (Low ι H n)}

omit [DecidableEq ι] in
lemma grouped_mono {m : ℕ} {A : Set (F ι H m)} (ht : 0≤t) (e : R≤B)
    (u : Grouped N t h R S A) : Grouped N t h B S A :=
  fun _ hx _ hy => (u _ hx _ hy).mono ht e

lemma grouped_base (ht : 0≤t) (hu : t≤1) (hr : 0≤R)
    (u : Grouped N t h R S A) :
    Grouped N t h (baseCost ι H n R) S (lower ι H n '' A) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact project_pair ht hu hr (u x hx y hy)

lemma grouped_section (ht : 0<t) (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (u : Grouped N t h R S U) {a : Low ι H n} (ha : a ∈ U) :
    Grouped N t h (sectionCost n R) S ((coords b t).sectionPoint a '' U) := by
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
  rw [section_point,section_point]
  exact section_pair ht hr hh hn (u a ha v hv) (u a ha w hw)

def axesOf (t : ℝ) (A : Set (High ι H n)) := (fun x => ((coords b t).split x).1) '' A
def baseOf (t : ℝ) (A : Set (High ι H n)) := (coords b t).lower '' A
def hull (t : ℝ) (A : Set (High ι H n)) :=
  (coords b t).split.symm '' (axesOf b t A ×ˢ baseOf b t A)

lemma hull_in (t : ℝ) (A : Set (High ι H n)) : A ⊆ hull b t A := by
  intro x hx
  exact ⟨(coords b t).split x,⟨⟨x,hx,rfl⟩,⟨x,hx,((coords b t).proj x).symm⟩⟩,
    (coords b t).split.symm_apply_apply x⟩

lemma hull_split (t : ℝ) (A : Set (High ι H n)) (x : High ι H n) :
    x ∈ hull b t A ↔ (coords b t).split x ∈ axesOf b t A ×ˢ baseOf b t A := by
  constructor
  · rintro ⟨p,hp,rfl⟩;rwa [Equiv.apply_symm_apply]
  · exact fun h => ⟨_,h,(coords b t).split.symm_apply_apply _⟩

lemma in_rectangle {x : High ι H n} (hx : x ∈ hull b t A) :
    ∃ a ∈ A, ∃ c ∈ A, x = rectangle b t a c := by
  obtain ⟨⟨z,u⟩,⟨⟨a,ha,hz⟩,⟨c,hc,hu⟩⟩,rfl⟩ := hx
  change _ = z at hz
  change _ = u at hu
  subst z;subst u
  exact ⟨_,ha,_,hc,rfl⟩

theorem grouped_hull (ht : 0<t) (hu : t≤1) (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (u : Grouped N t h R S A) :
    Grouped N t h (centerCost ι H n R) S (hull b t A) := by
  intro x hx y hy
  obtain ⟨a,ha,c,hc,rfl⟩ := in_rectangle b hx
  obtain ⟨v,hv,w,hw,rfl⟩ := in_rectangle b hy
  exact rectangle_pair b ht hu hr hh hn (u a ha c hc) (u v hv w hw) (u a ha v hv)

lemma hull_closed (t : ℝ) (A : Set (High ι H n)) :
    hull b t (hull b t A) = hull b t A := by
  apply Set.Subset.antisymm _ (hull_in ..)
  rintro x hx
  obtain ⟨a,ha,c,hc,rfl⟩ := in_rectangle b hx
  apply (hull_split b t A _).mpr
  change (coords b t).split ((coords b t).split.symm
    (((coords b t).split a).1,(coords b t).lower c)) ∈ _
  rw [Equiv.apply_symm_apply,←(coords b t).proj]
  exact ⟨((hull_split b t A _).mp ha).1,((hull_split b t A _).mp hc).2⟩

lemma center_ge_section (ι : Type) [Fintype ι] (H : Radius) (n : ℕ) (hr : 0≤R) :
    sectionCost n (baseCost ι H n R) ≤ centerCost ι H n R := le_add_of_nonneg_left hr

theorem cut_write (hb : b.Valid j) (ht : 0<t) (hu : t≤1)
    (hr : 0≤R) (hh : 0≤h) (hn : n+2≤N)
    (u : Grouped N t h R S A) {a : Low ι H n} (ha : a ∈ baseOf b t A) :
    ∃ V, (b.test (probes ι H (n+1) N h S ht.le
      (hr.trans (center_ge ι H n hr)))).cloud.good 0 V ∧
      ∀ z ∈ axesOf b t A, z*(coords b t).anti a ∈ V := by
  let W := (fun z => z*(coords b t).anti a) '' axesOf b t A
  obtain ⟨y,hy,hay⟩ := ha
  have hw : ∀ z ∈ W, ∀ w ∈ W,
      NearTop b N t h (amount (centerCost ι H n R) 0) S z w := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    rw [amount_zero,←hay]
    exact centered_pair b ht hu hr hh hn (u _ hx _ hy) (u _ hw _ hy) (u _ hx _ hw)
  obtain ⟨V,hV,hc⟩ := write b hb ht (hr.trans (center_ge ι H n hr)) hw
  exact ⟨_,hV,fun z hz => hc ⟨z,hz,rfl⟩⟩

end HaefligerThurston.Fourier.Center
