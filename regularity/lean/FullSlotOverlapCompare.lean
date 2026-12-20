import FullSlotOverlap

/-!
# Transfer the common patch into either compact support subcomplex
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Overlap
open ThinArray ThinArray.Slit Tail Tail.Bar Set Filter Assembly
open ThinArray.Sheet (E)

variable {I D J P K Q H V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n p : ℕ} {a : Weight I}

open scoped Classical

variable {A B : Slit.Layers a V H} {Y : Medium a V}

lemma first_subtest (e : (A.patch ∅).mark ≤ (B.patch ∅).mark)
    (f : (B.patch ∅).mark ≤ Y.val) :
    Full.Subtest (Layers.initial A Y) (Layers.initial B Y) := by
  intro n x hx
  obtain ⟨y,rfl⟩ := ((A.patch ∅).lift_label (e.trans f) x).mp hx
  apply ((B.patch ∅).lift_label (X:=Y) f _).mpr
  exact ⟨(Medium.inclusion (X:=A.base) (Y:=B.base) e).f y,rfl⟩

theorem first_comparison (f : (B.patch ∅).mark ≤ Y.val) (hp : 0 < p)
    (res : ∀ i, 0 < i → i ≤ p → Resolution (A.patch ∅).mark (B.patch ∅).mark i) :
    Computes (Layers.initial A Y).source (Layers.initial B Y).source p := by
  let e := (res p hp le_rfl).le
  have ha : (Layers.initial A Y).source = (A.patch ∅).supported Y (e.trans f) := by
    apply domain_equal
    intro k z
    rw [Test.source_span,Patch.supported_eq]
    rfl
  have hb : (Layers.initial B Y).source = (B.patch ∅).supported Y f := by
    apply domain_equal
    intro k z
    rw [Test.source_span,Patch.supported_eq]
    rfl
  rw [ha,hb]
  refine Computes.image (Medium.inclusion (X:=A.base) (Y:=B.base) e).chain
    (Medium.inclusion (X:=B.base) (Y:=Y) f).chain
    (Medium.inclusion (X:=A.base) (Y:=Y) (e.trans f)).chain
    (Medium.include_injective _)
    (Medium.include_injective _) (fun z => (Medium.include_comp e f z).symm) ?_
  rintro (_|i) hi
  · have zero (M : Placement.Linear.Model) : Subsingleton (M.complex.H 0) := by
      apply (M.complex.vanishes _).mpr
      intro z hz
      have e : z ∈ M.grade 0 := hz.1
      rw [Placement.Linear.Model.grade_zero,AddSubgroup.mem_bot] at e
      rw [e]
      exact AddSubgroup.zero_mem _
    exact ⟨fun _ _ _ => (zero _).elim _ _,fun _ => ⟨0,(zero _).elim _ _⟩⟩
  exact Medium.inclusion_bijective (X:=A.base) (Y:=B.base) e
    (res _ (Nat.succ_pos _) hi).compare

end HaefligerThurston.FiniteSlot.Overlap
