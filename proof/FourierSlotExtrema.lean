import FourierSlotSystems
/-!
# The two actual endpoints in each reserved coordinate of a room
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open Graph Graph.Color
variable {N : ℕ} {M : Localize.Markers ι N} {R : Set ι} {a : ι→ℝ} {z : Space ι}

namespace Boxes

variable {i : ι} {c : Code M R}

def probes (M : Localize.Markers ι N) (R : Set ι) (i : ι) :=
  Finset.univ.filter (fun j : Probe M R => j.val.1=i)

def lowers (a : ι→ℝ) (c : Code M R) (i : ι) :=
  insert (a i) ((probes M R i).image (bottom c))

def limitTop (a : ι→ℝ) (c : Code M R) (i : ι) :=
  insert (a i+1) ((probes M R i).image (fun p => bottom c p+1))

def left (a : ι→ℝ) (c : Code M R) (i : ι) :=
  (lowers a c i).max' (Finset.insert_nonempty ..)+width N

def right (a : ι→ℝ) (c : Code M R) (i : ι) :=
  (limitTop a c i).min' (Finset.insert_nonempty ..)-width N

lemma initial (a : ι→ℝ) (c : Code M R) (i : ι) :
    a i+width N ≤ left a c i ∧ right a c i ≤ a i+1-width N :=
  ⟨add_le_add_left (Finset.le_max' _ _ (Finset.mem_insert_self ..)) _,
    sub_le_sub_right (Finset.min'_le _ _ (Finset.mem_insert_self ..)) _⟩

lemma bounds (a : ι→ℝ) (c : Code M R) {p : Probe M R} (e : p.val.1=i) :
    bottom c p+width N ≤ left a c i ∧ right a c i ≤ bottom c p+1-width N := by
  have h : p∈probes M R i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
  exact ⟨add_le_add_left (Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ h))) _,
    sub_le_sub_right (Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun p => bottom c p+1) h))) _⟩

lemma eq_left (a : ι→ℝ) (c : Code M R) (i : ι) :
    left a c i=a i+width N ∨ ∃ p : Probe M R, p.val.1=i ∧ left a c i=bottom c p+width N := by
  have e := Finset.max'_mem (lowers a c i) (Finset.insert_nonempty ..)
  rcases Finset.mem_insert.mp e with e|h
  · left;rw [left,e]
  obtain ⟨p,w,he⟩ := Finset.mem_image.mp h
  exact Or.inr ⟨_,(Finset.mem_filter.mp w).2,congrArg (· + width N) he.symm⟩

lemma eq_right (a : ι→ℝ) (c : Code M R) (i : ι) :
    right a c i=a i+1-width N ∨ ∃ p : Probe M R, p.val.1=i ∧ right a c i=bottom c p+1-width N := by
  have e := Finset.min'_mem (limitTop a c i) (Finset.insert_nonempty ..)
  rcases Finset.mem_insert.mp e with e|h
  · left;rw [right,e]
  obtain ⟨p,w,he⟩ := Finset.mem_image.mp h
  exact Or.inr ⟨_,(Finset.mem_filter.mp w).2,congrArg (· - width N) he.symm⟩

lemma slot_le (h : z∈cell a (width N) c) (u : i∈R) :
    left a c i<z i ∧ z i<right a c i := by
  constructor
  · rcases eq_left a c i with e|⟨p,rfl,e⟩
    · rw [e];exact (h.1 i u).1
    rw [e];exact (h.2 p).1
  rcases eq_right a c i with e|⟨p,rfl,e⟩
  · rw [e];exact (h.1 i u).2
  rw [e];exact (h.2 p).2

lemma positive (s : Active M a R) (u : i∈R) : left a s.val i<right a s.val i := by
  obtain ⟨x,hx⟩ := s.property
  exact (slot_le hx u).1.trans (slot_le hx u).2

end Boxes

end HaefligerThurston.Fourier.Slot
