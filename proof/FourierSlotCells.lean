import FourierSlotExtrema
import SlitCellSelectors
/-!
# The actual cell parameters for the disconnected vertical comparison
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
open ThinArray.Slit


def midpoint (a : ι→ℝ) (c : Code M R) (i : ι) :=
  left a c i+right a c i-2*a i-1

def radius (a : ι→ℝ) (c : Code M R) (i : ι) :=
  right a c i-left a c i

lemma bounded (a : ι→ℝ) (c : Code M R) (i : ι) :
    |midpoint a c i|+radius a c i≤1 := by
  rw [←le_sub_iff_add_le,abs_le,midpoint,radius]
  have := width_pos N
  constructor <;> linarith [(initial a c i).1,(initial a c i).2]

lemma disjoint (a : ι→ℝ) {c d : Code M R} (u : c≠d) :
    ∃ i : R, radius a c i + radius a d i ≤ |midpoint a c i-midpoint a d i| := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp u
  have v : (c p).val≠(d p).val := fun e => hp (Fin.ext e)
  refine ⟨⟨p.val.1,p.property.2⟩,?_⟩
  obtain ⟨l,r⟩ := bounds a c (p:=p) rfl
  obtain ⟨l',r'⟩ := bounds a d (p:=p) rfl
  dsimp only [bottom] at l r l' r'
  dsimp only [midpoint,radius]
  have e := width_pos N
  rcases lt_or_gt_of_ne v with h|h
  · have t : ((c p).val:ℝ)+1 ≤ (d p).val := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)
  · have t : ((d p).val:ℝ)+1 ≤ (c p).val := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)

lemma lower (M : Localize.Markers ι N) (a : ι→ℝ) (R : Set ι) :
    ∃ δ : ℝ, 0<δ ∧ ∀ c : Active M a R, ∀ i : R, δ≤radius a c.val i := by
  let f := fun p : Active M a R × R => radius a p.1.val p.2.val
  let opts := insert (1:ℝ) (Finset.univ.image f)
  have e : opts.Nonempty := Finset.insert_nonempty ..
  refine ⟨opts.min' e,?_,fun c i => Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(c,i),Finset.mem_univ _,rfl⟩))⟩
  apply (Finset.lt_min'_iff ..).mpr
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|h
  · exact zero_lt_one
  obtain ⟨⟨c,i⟩,_,rfl⟩ := Finset.mem_image.mp h
  exact sub_pos.mpr (positive c i.property)

def data (I : Type) (M : Localize.Markers ι N) (a : ι→ℝ) (R : Set ι) :
    Cells I (Active M a R) R where
  center c _ i := midpoint a c.val i.val
  width c _ i := radius a c.val i.val
  floor := (lower M a R).choose
  positive := (lower M a R).choose_spec.1
  lower c _ i := (lower M a R).choose_spec.2 c i
  apart _ _ e _ := disjoint a (fun h => e (Subtype.ext h))

theorem data_bounded (I : Type) (M : Localize.Markers ι N) (a : ι→ℝ) (R : Set ι) :
    (data I M a R).Bounded := fun _ _ _ => bounded _ _ _

def coord (a : ι→ℝ) (z : Space ι) (i : ι) := 2*(z i-a i)-1

lemma open_iff (a : ι→ℝ) (c : Code M R) (z : Space ι) (i : ι) :
    |coord a z i-midpoint a c i|<radius a c i ↔ left a c i<z i ∧ z i<right a c i := by
  rw [abs_lt,coord,midpoint,radius]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

end Boxes

end HaefligerThurston.Fourier.Slot
