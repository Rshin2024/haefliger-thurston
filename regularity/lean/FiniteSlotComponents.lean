import FiniteSlotDisjoint
import FiniteSlotBinary

/-!
# Arbitrary finite disjoint unions of open convex cells
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model ordinary)
open Placement.Linear.Model
open Assembly Set

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n p : ℕ}

lemma Interior.empty_label (x : (Interior.space (∅ : Set E)).obj n) :
    x = (Interior.space (∅ : Set E)).base n := by
  apply Subtype.ext
  obtain ⟨K,_,e,q⟩ := x.property
  exact Plot.ext (fun t => Equiv.ext (fun z => q t z (fun hz => e hz)))

lemma Interior.empty_zero (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    Subsingleton ((Interior.space (∅ : Set E)).complex.H n) := by
  let M := Interior.space (∅ : Set E)
  have he : M.grade n ≤ M.complex.bounds n := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    rw [Interior.empty_label x,red_base]
    exact AddSubgroup.zero_mem _
  exact (M.complex.vanishes _).mpr (fun _ hz => he hz.1)

namespace Rooms

def part (U : Rooms I E) (s : Finset I) := ⋃ i ∈ s, U.cell i

lemma empty (U : Rooms I E) : U.part ∅ = ∅ := by simp [part]

lemma univ [Fintype I] (U : Rooms I E) : U.part Finset.univ = U.total := by simp [part,total]

lemma part_insert [DecidableEq I] (U : Rooms I E) (i : I) (s : Finset I) :
    U.part (insert i s) = U.cell i ∪ U.part s := by
  simp [part]

lemma open_part (U : Rooms I E) (s : Finset I) : IsOpen (U.part s) :=
  isOpen_iUnion (fun i => isOpen_iUnion (fun _ => U.opened i))

lemma disjoint_part (U : Rooms I E) {s : Finset I} {i : I} (hi : i ∉ s) :
    Disjoint (U.cell i) (U.part s) := by
  apply disjoint_left.mpr
  intro z hz he
  obtain ⟨j,hj,k⟩ := mem_iUnion₂.mp he
  exact disjoint_left.mp (U.separate i j (fun e => hi (e.symm ▸ hj))) hz k

variable [FiniteDimensional ℝ E]

lemma part_low (U : Rooms I E) (h : Basis.AcyclicBelow (ordinary E).complex p) (s : Finset I) :
    Basis.AcyclicBelow (Interior.space (U.part s)).complex p := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [U.empty];exact fun _ _ _ => Interior.empty_zero E _
  | @insert i s hi ih =>
    rw [U.part_insert]
    exact (Interior.union (U.opened i) (U.open_part s) (U.disjoint_part hi)).lower
      (Interior.low (U.opened i) (U.convex i) (U.occupied i) h) ih

theorem low [Finite I] (U : Rooms I E) (h : Basis.AcyclicBelow (ordinary E).complex p) :
    Basis.AcyclicBelow (Interior.space U.total).complex p := by
  let _ := Fintype.ofFinite I
  rw [← U.univ]
  exact U.part_low h _

variable {U V : Rooms I E}

omit [FiniteDimensional ℝ E] in
lemma part_subset (e : ∀ i, U.cell i ⊆ V.cell i) (s : Finset I) : U.part s ⊆ V.part s :=
  iUnion_mono fun i => iUnion_mono fun _ => e i

lemma part_bijective (e : ∀ i, U.cell i ⊆ V.cell i)
    (h : Basis.AcyclicBelow (ordinary E).complex (n+1)) (s : Finset I) :
    ∀ k : U.part s ⊆ V.part s, Function.Bijective ((Interior.incl k).chain.map (n+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [U.empty,V.empty]
    intro k
    have he := Interior.empty_zero E (n+1)
    exact ⟨fun _ _ _ => he.elim _ _,fun _ => ⟨0,he.elim _ _⟩⟩
  | @insert i s hi ih =>
    rw [U.part_insert,V.part_insert]
    intro k
    let F := Interior.union (U.opened i) (U.open_part s) (U.disjoint_part hi)
    let G := Interior.union (V.opened i) (V.open_part s) (V.disjoint_part hi)
    have tr : F.Transports G (Interior.incl (e i)) (Interior.incl (part_subset e s))
        (Interior.incl k) := fun _ _ _ => rfl
    exact tr.bijective (Interior.low (U.opened i) (U.convex i) (U.occupied i) h)
      (Interior.low (V.opened i) (V.convex i) (V.occupied i) h)
      (Interior.inclusion (U.opened i) (U.convex i) (U.occupied i)
        (V.opened i) (V.convex i) (e i) _) (ih _)

theorem inclusion [Finite I] (e : ∀ i, U.cell i ⊆ V.cell i)
    (h : Basis.AcyclicBelow (ordinary E).complex (n+1)) :
    ∀ k : U.total ⊆ V.total, Function.Bijective ((Interior.incl k).chain.map (n+1)) := by
  let _ := Fintype.ofFinite I
  rw [← U.univ,← V.univ]
  exact part_bijective e h _

end Rooms
end HaefligerThurston.FiniteSlot
