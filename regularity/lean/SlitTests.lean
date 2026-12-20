import SlitSmoothIso

/-!
# Reading compact and selected-sheet projection kernels

The label test for a quotient by a normal subgroup records the value
at every parameter choice. The reduced condition on the bar side is
automatic for a kernel of any group projection.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter AffinePlot Placement.Linear Refinement Tail

variable {I E J G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [Group H] {a : Weight I} {X : Medium a E} {n : ℕ}
  {A : Subgroup (ambient a E)} [A.Normal] {B : J → Subgroup (ambient a E)}
    [∀ j, (B j).Normal]

lemma kernel_reduced (φ : G →* H) : (Bar.push φ).ker ≤ Bar.reduced G := by
  intro z hz
  change Bar.push φ z = 0 at hz
  change Bar.push (1 : G →* G) z = 0
  have e : (1 : H →* G).comp φ = 1 := rfl
  rw [← e,← Bar.push_comp,hz,map_zero]

namespace TestMap

def quotient (X : Medium a E) (h : Compatible A) : TestMap X where
  target := X.val ⧸ A.subgroupOf X.val
  map := QuotientGroup.mk' _
  ok := X.respects_quotient A h

def compact (X : Medium a E) (h : Compatible A) : Unit → TestMap X :=
  fun _ => quotient X h

def sheet (X : Medium a E) (h : Compatible A) (k : ∀ j, Compatible (B j)) :
    Option J → TestMap X
  | none => quotient X h
  | some j => quotient X (k j)

lemma compact_eq (X : Medium a E) (h : Compatible A) :
    tests (compact X h) = Discrete.compact (A.subgroupOf X.val) := by
  apply le_antisymm
  · exact fun z hz => AddSubgroup.mem_iInf.mp hz.2 ()
  exact fun z hz => ⟨kernel_reduced (QuotientGroup.mk' (A.subgroupOf X.val)) hz,
    AddSubgroup.mem_iInf.mpr fun _ => hz⟩

lemma sheet_eq (X : Medium a E) (h : Compatible A) (k : ∀ j, Compatible (B j)) :
    tests (sheet X h k) = Discrete.selected (A.subgroupOf X.val)
      (fun j => (B j).subgroupOf X.val) := by
  apply le_antisymm
  · intro z hz
    have e := AddSubgroup.mem_iInf.mp hz.2
    exact ⟨e none,AddSubgroup.mem_iInf.mpr fun j => e (some j)⟩
  intro z hz
  refine ⟨kernel_reduced (QuotientGroup.mk' (A.subgroupOf X.val)) hz.1,
    AddSubgroup.mem_iInf.mpr ?_⟩
  rintro (_|j)
  · exact hz.1
  exact AddSubgroup.mem_iInf.mp hz.2 j

def identify (F : J → TestMap X) {S : AddSubgroup (Bar X.val)} (e : tests F = S)
    (n : ℕ) : (relative F).C.H (n+1) ≃+ Bar.Homology S (n+1) := by
  subst S
  exact comparison F n

lemma identify_cls (F : J → TestMap X) {S : AddSubgroup (Bar X.val)} (e : tests F = S)
    (x : (relative F).C.cycles (n+1)) (u : Bar.cyc S (n+1))
    (h : X.observations.vertices x.val = u.val) :
    identify F e n ((relative F).C.cls _ x) = Bar.cls _ _ u := by
  subst S
  exact (comparison_cls F x).trans (congrArg (Bar.cls _ _) (Subtype.ext h))

lemma selected_vanishes (X : Medium a E) (h : Compatible A) (k : ∀ j, Compatible (B j))
    (hs : Subsingleton (Bar.Homology (Discrete.selected (A.subgroupOf X.val)
      (fun j => (B j).subgroupOf X.val)) n)) :
    Subsingleton ((relative (sheet X h k)).C.H n) := by
  cases n with
  | zero => exact vertex_zero _
  | succ n => exact (identify _ (sheet_eq X h k) n).toEquiv.subsingleton_congr.mpr hs

lemma compact_vanishes (X : Medium a E) (h : Compatible A)
    (hs : Subsingleton (Bar.Homology (Discrete.compact (A.subgroupOf X.val)) n)) :
    Subsingleton ((relative (compact X h)).C.H n) := by
  cases n with
  | zero => exact vertex_zero _
  | succ n => exact (identify _ (compact_eq X h) n).toEquiv.subsingleton_congr.mpr hs

end TestMap
end HaefligerThurston.ThinArray.Slit
