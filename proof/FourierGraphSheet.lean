import FourierGraphTight
/-!
# Literal deck changes and crossing estimates on half-open sheets
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

namespace Sheet
open Filter
variable {X : Type} {c d b : ι→ℝ} {x y : Space ι} {r : ℝ}

def index (c : ι→ℝ) (x : Space ι) : ι→ℤ := fun i => ⌊x i-c i⌋
def change (c d : ι→ℝ) (x : Space ι) : Space ι :=
  WithLp.toLp 2 (fun i => x i + ↑(index c x i - index d x i))
def seam (c : ι→ℝ) (r : ℝ) := ⋃ i, collarAt i (c i) r

section
omit [Fintype ι]
lemma change_coord (c d : ι→ℝ) (x : Space ι) (i : ι) :
    change c d x i = x i + ↑(index c x i - index d x i) := rfl

lemma preserve (c d : ι→ℝ) (x : Space ι) : project (change c d x) = project x := by
  funext i
  change circle (x i + ↑(index c x i-index d x i))=circle (x i)
  simpa only [Int.cast_neg,sub_neg_eq_add] using circle_sub (x i) (-(index c x i-index d x i))

lemma index_change (b c d : ι→ℝ) (x : Space ι) :
    index b (change c d x) = index b x + (index c x-index d x) := by
  funext i
  simp only [index,change_coord,add_sub_right_comm,Int.floor_add_intCast,Pi.add_apply,Pi.sub_apply]

lemma keeps (c d : ι→ℝ) (x : Space ι) : index d (change c d x) = index c x := by
  rw [index_change];abel

lemma composite (b c d : ι→ℝ) (x : Space ι) :
    change c d (change b c x) = change b d x := by
  ext i
  simp only [change_coord,index_change,Pi.add_apply,Pi.sub_apply,Int.cast_sub,Int.cast_add]
  ring

lemma identity (c : ι→ℝ) (x : Space ι) : change c c x=x := by
  ext i;rw [change_coord,sub_self,Int.cast_zero,add_zero]

def rename (c d : ι→ℝ) : Equiv.Perm (Space ι) where
  toFun := change c d
  invFun := change d c
  left_inv x := by rw [composite,identity]
  right_inv x := by rw [composite,identity]

lemma unchanged {i : ι} (e : c i=d i) (x : Space ι) : change c d x i=x i := by
  rw [change_coord,index,index,e,sub_self,Int.cast_zero,add_zero]

lemma short {i : ι} (hc : c i∈Set.Ioc (-1:ℝ) 0) (hd : d i∈Set.Ioc (-1:ℝ) 0) :
    |change c d x i-x i|≤1 := by
  rw [change_coord,add_sub_cancel_left]
  have le (c d : ι→ℝ) (h : c i∈Set.Ioc (-1:ℝ) 0) (e : d i∈Set.Ioc (-1:ℝ) 0) :
      index c x i ≤ index d x i + 1 := by
    apply Int.le_of_lt_add_one
    change ⌊x i-c i⌋ < index d x i + 1 + 1
    rw [Int.floor_lt]
    have w := Int.lt_floor_add_one (x i-d i)
    simp only [index,Int.cast_add,Int.cast_one]
    linarith [h.1,e.2]
  have h : |index c x i-index d x i| ≤ 1 :=
    abs_le.mpr (by have := le c d hc hd;have := le d c hd hc;omega)
  rw [←Int.cast_abs];exact (Int.cast_le.mpr h).trans_eq Int.cast_one


lemma near_coordinate {x y c r : ℝ} (e : ⌊x-c⌋≠⌊y-c⌋) (h : |y-x|≤r) :
    collar c r (circle y) := by
  have hy := Int.floor_le (y-c)
  have hy' := Int.lt_floor_add_one (y-c)
  have hx := Int.floor_le (x-c)
  have hx' := Int.lt_floor_add_one (x-c)
  rcases lt_or_gt_of_ne e with e|e
  · refine ⟨_,circle_sub y ⌊y-c⌋,?_⟩
    have ha : (⌊x-c⌋:ℝ)+1≤⌊y-c⌋ := by exact_mod_cast (by omega : ⌊x-c⌋+1≤⌊y-c⌋)
    rw [abs_le];constructor <;> linarith [abs_le.mp h]
  · refine ⟨_,circle_sub y (⌊y-c⌋+1),?_⟩
    have ha : (⌊y-c⌋:ℝ)+1≤⌊x-c⌋ := by exact_mod_cast (by omega : ⌊y-c⌋+1≤⌊x-c⌋)
    rw [Int.cast_add,Int.cast_one,abs_le];constructor <;> linarith [abs_le.mp h]

end
lemma crossing (c : ι→ℝ) (h : ‖y-x‖ ≤ r) :
    index c x=index c y ∨ project y∈seam c r := by
  by_cases e : index c x=index c y
  · exact Or.inl e
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  have hv : |y i-x i|≤r := by
    rw [←Real.norm_eq_abs];exact (PiLp.norm_apply_le (y-x) i).trans h
  exact Or.inr (Set.mem_iUnion.mpr ⟨i,near_coordinate hi hv⟩)

end Sheet

end HaefligerThurston.Fourier.Graph
