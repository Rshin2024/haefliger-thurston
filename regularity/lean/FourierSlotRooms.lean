import FourierSlotIntervals
import FiniteSlotSystem
/-!
# Concrete finite rooms, a uniform buffer and separation from all translated seam tests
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


def width (N : ℕ) := band N/8
lemma width_pos (N : ℕ) : 0<width N := div_pos (spaced _).pos (by norm_num)
lemma width_bound (N : ℕ) : width N < band N/4 := by unfold width;linarith [(spaced N).pos]

abbrev Active (M : Localize.Markers ι N) (a : ι→ℝ) (R : Set ι) :=
  {b : Code M R // (cell a (width N) b).Nonempty}

def rooms (M : Localize.Markers ι N) (a : ι→ℝ) (R : Set ι) :
    FiniteSlot.Rooms (Active M a R) (Space ι) where
  cell c := cell a (width N) c.val
  opened _ := opened ..
  convex _ := convex ..
  occupied c := c.property
  separate _ _ e := separate (width_pos N).le (fun h => e (Subtype.ext h))

omit [Fintype ι] in
lemma bottom_choice (ha : ∀ i, a i ∈ Set.Ioc (-1:ℝ) 0)
    (h : Within M a R z) (p : Probe M R) :
    ∃ r : Fin 3, (r.val:ℤ)-1=⌊z p.val.1-Graph.center N p.val.2⌋ := by
  have e := h.1 _ p.property.2
  have f := ha p.val.1
  have u := Graph.range N p.val.2
  have v : (-1:ℤ)≤⌊z p.val.1-Graph.center N p.val.2⌋ := by
    rw [Int.le_floor]
    push_cast
    linarith [e.1,f.1,u.2,(spaced N).pos]
  have w : ⌊z p.val.1-Graph.center N p.val.2⌋<(2:ℤ) := by
    rw [Int.floor_lt]
    push_cast
    linarith [e.2,f.2,u.1,(spaced N).pos]
  exact ⟨⟨(⌊z p.val.1-Graph.center N p.val.2⌋+1).toNat,by omega⟩,by dsimp;omega⟩

omit [Fintype ι] in
lemma selected (ha : ∀ i, a i ∈ Set.Ioc (-1:ℝ) 0) (h : Within M a R z) :
    ∃ b : Code M R, ((∀ i∈R, z i∈Set.Icc (a i+band N/4) (a i+1-band N/4)) ∧
       ∀ p : Probe M R, z p.val.1∈Set.Icc (bottom b p+band N/4) (bottom b p+1-band N/4)) := by
  choose b e using bottom_choice ha h
  refine ⟨b,h.1,fun p => ?_⟩
  have f := h.2 p.val p.property.1 p.property.2
  let k := ⌊z p.val.1-Graph.center N p.val.2⌋
  have l := Int.floor_le (z p.val.1-Graph.center N p.val.2)
  have r := Int.lt_floor_add_one (z p.val.1-Graph.center N p.val.2)
  have low := f k
  have up := f (k+1)
  dsimp only [k] at low up
  rw [abs_of_nonneg (by linarith)] at low
  rw [Int.cast_add,Int.cast_one,abs_of_nonpos (by linarith)] at up
  have t := congrArg (fun x : ℤ => (x:ℝ)) (e p)
  dsimp only at t
  push_cast at t
  rw [bottom,Set.mem_Icc]
  constructor <;> linarith

lemma covers (ha : ∀ i, a i ∈ Set.Ioc (-1:ℝ) 0) (h : Within M a R z) :
    z∈(rooms M a R).total := by
  obtain ⟨b,e⟩ := selected ha h
  have q := width_bound N
  have v : z∈cell a (width N) b := by
    obtain ⟨u,w⟩ := e
    constructor
    · intro i hi
      constructor <;> linarith [(u i hi).1,(u i hi).2]
    · intro p
      constructor <;> linarith [(w p).1,(w p).2]
  exact Set.mem_iUnion.mpr ⟨⟨b,z,v⟩,v⟩

lemma tube_covered (ha : ∀ i, a i ∈ Set.Ioc (-1:ℝ) 0) (v : Axis ι) (t : ℝ) :
    tube M a R v t ⊆ (rooms M a R).total := fun _ e => covers ha e.2.2

lemma strip {i : ι} (hi : i∈R) : (rooms M a R).total ⊆ stripAt a i := by
  intro x h
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp h
  have v := (show x∈cell a (width N) c.val from hc).1 _ hi
  exact ⟨by linarith [v.1,width_pos N],by linarith [v.2,width_pos N]⟩

end Boxes

end HaefligerThurston.Fourier.Slot
