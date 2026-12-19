import FiniteSlotFirst

/-!
# Three factors of the gapped chain group

The first factor is the compact inner plot. The second combines
the exterior finite field with all the remaining slots.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup

variable {I O M L : Model} {A : Action M} {C : Action O} {J W : Type} {n p : ℕ}

lemma product_ker_swap (R : Test C) (T : Test A) {z : (both O M).A} :
    z ∈ (R.product T).ker n ↔ z ∈ (swap (factor O M)).ker T R n :=
  ⟨fun h => pair_mono (M:=both O M) (R:=(R.product T).same)
    (S:=(swap (factor O M)).same T R) (fun _ _ e => ⟨e.2,e.1⟩) h,
   fun h => pair_mono (M:=both O M) (S:=(R.product T).same)
    (R:=(swap (factor O M)).same T R) (fun _ _ e => ⟨e.2,e.1⟩) h⟩

structure Split (F : Product I (both O M) L) (B : Action I) (C : Action O)
    (Q : Equations A J) (R : J → Test C) (H : J → AddSubgroup (FreeAbelianGroup W))
    (n : ℕ) (z : Col W L) : Prop where
  compact : ∀ w, z w ∈ F.ker (Test.blind B) ((Test.exactly C).product Q.compact) n
  sheet : ∀ j, ∀ w ∈ H j, z w ∈ F.ker (Test.exactly B) ((R j).product (Q.sheet j)) n
  tail : (factor O M).second.linear.comp (F.second.linear.comp z) = 0

namespace Split

variable {F : Product I (both O M) L} {B : Action I}
  {Q : Equations A J} {R : J → Test C} {H : J → AddSubgroup (FreeAbelianGroup W)}
  {z v : Col W L}

lemma grade (h : Split F B C Q R H n z) (w : FreeAbelianGroup W) : z w ∈ L.grade n :=
  F.ker_grade (h.compact w)

lemma add (h : Split F B C Q R H n z) (k : Split F B C Q R H n v) :
    Split F B C Q R H n (z+v) := by
  refine ⟨fun w => AddSubgroup.add_mem _ (h.compact w) (k.compact w),
    fun j w hw => AddSubgroup.add_mem _ (h.sheet j w hw) (k.sheet j w hw),?_⟩
  rw [AddMonoidHom.comp_add,AddMonoidHom.comp_add,h.tail,k.tail,add_zero]

lemma fill (h : Split F B C Q R H n z) : Split F B C Q R H (n+1) (F.fill.comp z) := by
  refine ⟨fun w => F.fill_blind B _ (L.grade_le _ (h.grade w)),
    fun j w hw => F.fill_kernel B (h.sheet j w hw),?_⟩
  apply AddMonoidHom.ext
  intro w
  change (factor O M).second.linear (F.second.linear (F.fill (z w))) = 0
  rw [(F.fill_sides _).2,map_zero]

lemma first_zero (h : Split F B C Q R H n z) (j : J) (w : FreeAbelianGroup W) (hw : w ∈ H j) :
    F.first.linear (z w) = 0 := F.first_exact _ (h.sheet j w hw)

lemma axis₁ (h : Split F B C Q R H n z) :
    Split F B C Q R H (n+1) (F.axis₁.linear.comp (I.primitive.comp (F.first.linear.comp z))) := by
  have hg (w) := primitive_mem (I.grade_le _ (F.first.grade (h.grade w)))
  refine ⟨fun w => F.axis₁_blind B _ (hg w),?_,?_⟩
  · intro j w hw
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,h.first_zero j w hw,
      map_zero,map_zero]
    exact AddSubgroup.zero_mem _
  apply AddMonoidHom.ext
  intro w
  change (factor O M).second.linear (F.second.linear
    (F.axis₁.linear (I.primitive (F.first.linear (z w))))) = 0
  rw [F.axis₁_second (hg w),map_zero]

end Split
end HaefligerThurston.FiniteSlot
