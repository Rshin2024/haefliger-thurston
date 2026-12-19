import FourierVerticalSeam
/-!
# Translating selected coordinates and gluing periodic increments
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I} {z x y : Space ι} {i j : ι}

open Graph

def relay (X Y : Stage ι I) (s : Finset ι) (z : Space ι) : Space ι :=
  WithLp.toLp 2 (fun j => z j + (if j∈s then (jump X Y z j:ℝ) else 0))

variable {s : Finset ι}

lemma relay_apply (X Y : Stage ι I) (s : Finset ι) (z : Space ι) (j : ι) :
    relay X Y s z j=z j+(if j∈s then (jump X Y z j:ℝ) else 0) := rfl

lemma relay_empty (X Y : Stage ι I) (z : Space ι) : relay X Y ∅ z=z := by
  ext j;simp [relay_apply]

lemma relay_all (X Y : Stage ι I) (z : Space ι) : relay X Y Finset.univ z=
    Sheet.change Y.anchor X.anchor z := by
  ext j;simp [relay_apply,Sheet.change_coord,jump]

lemma relay_insert (X Y : Stage ι I) (u : j∉s) (z : Space ι) :
    relay X Y (insert j s) z=relay X Y s z+along j (jump X Y z j) := by
  ext i
  by_cases h : i=j
  · subst i;simp [relay_apply,u,along_same]
  · simp [relay_apply,h,along_ne h]

lemma relay_preserve (X Y : Stage ι I) (s : Finset ι) (z : Space ι) :
    project (relay X Y s z)=project z := by
  induction s using Finset.induction_on with
  | empty => rw [relay_empty]
  | @insert j s h ih => rw [relay_insert _ _ h,along_project,ih]

lemma hit.relay (h : hit X j ρ z) (Y : Stage ι I) (s : Finset ι) :
    hit X j ρ (Vertical.relay X Y s z) := by
  obtain ⟨k,u,a⟩ := h
  exact ⟨k,u,by rw [relay_preserve];exact a⟩

lemma jump_along (X Y : Stage ι I) (z : Space ι) (i j : ι) (l : ℤ) :
    jump X Y (z+along i l) j=jump X Y z j := by
  by_cases h : j=i
  · subst j
    rw [jump,jump,Sheet.index,Sheet.index,Sheet.index,Sheet.index,PiLp.add_apply,along_same,
      add_sub_right_comm,add_sub_right_comm,Int.floor_add_intCast,Int.floor_add_intCast]
    omega
  · simp only [jump,Sheet.index,PiLp.add_apply,along_ne h,add_zero]

lemma relay_along (X Y : Stage ι I) (z : Space ι) (s : Finset ι) (i : ι) (l : ℤ) :
    relay X Y s (z+along i l)=relay X Y s z+along i l := by
  ext j
  rw [relay_apply,PiLp.add_apply,jump_along,PiLp.add_apply,relay_apply,add_right_comm]

lemma change_along (X Y : Stage ι I) (z : Space ι) (i : ι) (l : ℤ) :
    Sheet.change Y.anchor X.anchor (z+along i l)=Sheet.change Y.anchor X.anchor z+along i l := by
  rw [←relay_all,←relay_all,relay_along]

lemma Deckwise.relay {f : Space ι→Space ι} (k : Deckwise X ρ f)
    (Y : Stage ι I) (s : Finset ι) : Deckwise X ρ (f ∘ Vertical.relay X Y s) := by
  intro j u z e l
  rw [Function.comp_apply,Function.comp_apply,relay_along,k _ u _ (e.relay Y s)]

lemma Deckwise.change {f : Space ι→Space ι} (k : Deckwise X ρ f) (h : Link X Y) :
    Deckwise Y ρ (f ∘ Sheet.change Y.anchor X.anchor) := by
  intro j u z e l
  rw [Function.comp_apply,Function.comp_apply,change_along,k _ (h.reserve u) _ ((e.left h).change Y)]


end HaefligerThurston.Fourier.Vertical
