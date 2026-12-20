import FiniteSlotEquations
import FiniteSlotCover

/-!
# Transfer of the geometric chain group to the three-factor calculation
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.System
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup

variable {M : Model} {A : Action M} {E J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {U : Set E} (D : System A E J) (H : J → AddSubgroup (FreeAbelianGroup W))
  (F : Exterior U) (hu : IsOpen U)
  {z : Col W (slots E M)} {y : Col W (both F.gapped.model M)}

def split (n : ℕ) (v : Col W (both F.gapped.model M)) :=
  Split (F.product hu M) (innerRegion U).action F.outer.action D.tail
    (fun j => F.outer.limit (see (D.sheet j))) H n v

def readGap (z : Col W (slots E M)) := (F.gapped.recover M).comp z

def writeGap (y : Col W (both F.gapped.model M)) := (F.gapped.embed M).linear.comp y

omit [FiniteDimensional ℝ E] in
lemma support_gap (h : z ∈ (D.position H F.toSector U).fit n) (w) :
    z w ∈ span (slots E M) n (fun x => F.gapped.fits x.1) :=
  ((D.mem H).mp h).2.2.2 w

omit [FiniteDimensional ℝ E] in
lemma write_read (h : z ∈ (D.position H F.toSector U).fit n) :
    writeGap F (readGap F z) = z :=
  AddMonoidHom.ext (fun w => F.gapped.right_inverse (D.support_gap H F h w))

lemma read_split (he : ∀ j, U ⊆ D.sheet j) (h : z ∈ (D.position H F.toSector U).fit n) :
    D.split H F hu n (readGap F z) := by
  obtain ⟨a,b,c,_⟩ := (D.mem H).mp h
  have p := D.support_gap H F h
  refine ⟨fun w => (F.compact_eq hu _).mp
      (F.gapped.recover_test (see Uᶜ) _ (p w) (a w)),
    fun j w hw => (F.sheet_eq hu (he j) _).mp
      (F.gapped.recover_test (see _) _ (p w) (b j w hw)),?_⟩
  exact AddMonoidHom.ext (fun w => ((F.drop_eq hu A).mp
    (F.gapped.recover_test (Test.blind (slotAction E)) (Test.exactly A) (p w) (c w))).2)

lemma write_split (he : ∀ j, U ⊆ D.sheet j) (h : D.split H F hu n y) :
    writeGap F y ∈ (D.position H F.toSector U).fit n := by
  unfold split at h
  refine (D.mem H).mpr ⟨fun w => F.gapped.embed_test _ _ ((F.compact_eq hu _).mpr (h.compact w)),
    fun j w hw => F.gapped.embed_test _ _ ((F.sheet_eq hu (he j) _).mpr (h.sheet j w hw)),
    fun w => F.gapped.embed_test (Test.blind (slotAction E)) (Test.exactly A)
      ((F.drop_eq hu A).mpr ⟨h.grade w,DFunLike.congr_fun h.tail w⟩),?_⟩
  intro w
  exact F.gapped.embed_span ((both F.gapped.model M).grade_le _ (h.grade w))

omit [FiniteDimensional ℝ E] in
lemma write_d (y : Col W (both F.gapped.model M)) :
    (slots E M).d.comp (writeGap F y) = writeGap F ((both F.gapped.model M).d.comp y) :=
  AddMonoidHom.ext (fun _ => (F.gapped.embed M).commute _)

omit [FiniteDimensional ℝ E] in
lemma read_cycle (h : z ∈ (D.position H F.toSector U).C.cycles n) :
    (both F.gapped.model M).d.comp (readGap F z) = 0 :=
  F.gapped.recover_cycle (D.support_gap H F h.1) h.2

lemma write_boundary (he : ∀ j, U ⊆ D.sheet j) (h : z ∈ (D.position H F.toSector U).fit n)
    (k : D.split H F hu (n+1) y) (e : (both F.gapped.model M).d.comp y = readGap F z) :
    z ∈ (D.position H F.toSector U).C.bounds n := by
  refine ⟨_,D.write_split H F hu he k,?_⟩
  change (slots E M).d.comp (writeGap F y) = z
  rw [write_d,e,D.write_read H F h]

end HaefligerThurston.FiniteSlot.System
