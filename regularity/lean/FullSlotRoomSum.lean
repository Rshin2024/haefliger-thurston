import FullSlotRoomBinary

/-!
# Splitting the actual cycle over a finite list of chambers
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Smooth AffinePlot
open scoped Classical
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Placement.Linear (Model Binary ordinary)
open Placement.Linear.Model
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m : ℕ}
  (X : Stage ι I) (a : Weight I) (u : X.allowed)

def prune : List (Key X.tag) → Map (X.insideModel a u) (X.insideModel a u)
  | [] => Placement.Linear.identity _
  | c :: l => (prune l).comp (X.offRoom a u c)

lemma prune_apply (l : List (Key X.tag)) (x : X.Inside a u n) (i : I) (t : Point n)
    {z : Space ι} {c : Key X.tag} (h : z ∈ X.room.cell c) :
    (((X.prune a u l).f x).val.slot i).val t z =
      if c ∈ l then z else (x.val.slot i).val t z := by
  induction l generalizing x with
  | nil => rw [ite_eq_right (List.not_mem_nil : c ∉ [])];rfl
  | cons d l ih =>
    change (((X.prune a u l).f ((X.offRoom a u d).f x)).val.slot i).val t z = _
    rw [ih]
    by_cases e : c = d
    · subst d
      rw [ite_eq_left (List.mem_cons_self ..),X.offRoom_in _ _ _ _ _ _ h,ite_self]
    rw [X.offRoom_out _ _ _ _ _ _ (Set.disjoint_left.mp (X.room.separate _ _ e) h)]
    simp only [List.mem_cons,e,false_or]

lemma prune_zero (x : X.Inside a u n) :
    (X.prune a u (Finset.univ : Finset (Key X.tag)).toList).f x = (X.insideModel a u).base n := by
  apply Subtype.ext
  apply FiniteSlot.Full.Entry.ext
  intro i
  apply FiniteSlot.Plot.ext
  intro t
  apply Equiv.ext
  intro z
  by_cases he : z ∈ X.room.total
  · obtain ⟨c,hc⟩ := Set.mem_iUnion.mp he
    erw [X.prune_apply _ _ _ _ _ _ hc,ite_eq_left (Finset.mem_toList.mpr (Finset.mem_univ _))]
    rfl
  exact (X.inside_label _ _ _ _).outer t z he

lemma prune_zero_linear {z : (X.insideModel a u).A} (hz : z ∈ (X.insideModel a u).grade n) :
    (X.prune a u (Finset.univ : Finset (Key X.tag)).toList).linear z = 0 := by
  apply Refinement.eq_of_span (g:=0) _ hz
  rintro _ ⟨x,rfl⟩
  rw [Map.linear_red,X.prune_zero,red_base,AddMonoidHom.zero_apply]

lemma prune_sum (low : Basis.AcyclicBelow (X.insideModel a u).complex (n+1))
    (l : List (Key X.tag)) (h : l.Nodup)
    {z : (X.insideModel a u).A} (hz : z ∈ (X.insideModel a u).complex.cycles (n+1)) :
    z - (X.prune a u l).linear z - ∑ c ∈ l.toFinset, (X.onRoom a u c).linear z ∈
      (X.insideModel a u).complex.bounds (n+1) := by
  induction l generalizing z with
  | nil =>
    have e : (X.prune a u []).linear z = z := by
      apply on_gen (g:=AddMonoidHom.id _)
      intro k x
      rw [Map.linear_gen,AddMonoidHom.id_apply]
      rfl
    rw [e,sub_self,List.toFinset_nil,Finset.sum_empty,sub_zero]
    exact AddSubgroup.zero_mem _
  | cons c l ih =>
    obtain ⟨hc,hl⟩ := List.nodup_cons.mp h
    have a₀ := (X.roomBinary a u c).formula low hz.1
    rw [show (X.insideModel a u).d z = 0 from hz.2,map_zero,add_zero] at a₀
    have b : z - (X.onRoom a u c).linear z - (X.offRoom a u c).linear z ∈
        (X.insideModel a u).complex.bounds (n+1) :=
      ⟨_,(X.roomBinary a u c).fill_grade ((X.insideModel a u).grade_le _ hz.1),a₀⟩
    have r := ih hl ((X.offRoom a u c).chain.onCycles _ hz)
    have e : ∑ d ∈ l.toFinset, (X.onRoom a u d).linear ((X.offRoom a u c).linear z) =
        ∑ d ∈ l.toFinset, (X.onRoom a u d).linear z :=
      Finset.sum_congr rfl fun d hd => X.on_off_linear a u c d
        (fun h => hc (h ▸ List.mem_toFinset.mp hd)) z
    change (X.offRoom a u c).linear z - (X.prune a u l).linear ((X.offRoom a u c).linear z) -
      ∑ d ∈ l.toFinset, (X.onRoom a u d).linear ((X.offRoom a u c).linear z) ∈ _ at r
    rw [e] at r
    rw [prune,Map.comp_linear,List.toFinset_cons,Finset.sum_insert (mt List.mem_toFinset.mp hc)]
    convert AddSubgroup.add_mem _ b r using 1
    abel

theorem room_sum (low : Basis.AcyclicBelow (X.insideModel a u).complex (n+1))
    {z : (X.insideModel a u).A} (hz : z ∈ (X.insideModel a u).complex.cycles (n+1)) :
    z - ∑ c : Key X.tag, (X.onRoom a u c).linear z ∈
      (X.insideModel a u).complex.bounds (n+1) := by
  have e := X.prune_sum a u low _ (Finset.nodup_toList Finset.univ) hz
  rwa [X.prune_zero_linear a u hz.1,sub_zero,Finset.toList_toFinset] at e

end HaefligerThurston.Fourier.Vertical.Stage
