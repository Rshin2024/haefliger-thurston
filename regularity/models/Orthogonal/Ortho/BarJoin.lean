import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.UnitInterval

/-!
# Partial concatenation with a variable joining point

At parameter s follow the initial segment of a path up to s and then
a second path starting there. The first segment takes time s/2. Thus
at s = 0 one obtains the second path with its original parametrization.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoReduction
open scoped Topology unitInterval

variable {X Y : Type}

def clip (t : ℝ) : I := Set.projIcc 0 1 zero_le_one t

lemma clip_val (t : I) : clip t.val = t := Set.projIcc_val _ _

lemma clip_zero : clip 0 = 0 := clip_val 0
lemma clip_one : clip 1 = 1 := clip_val 1

def join (s : I) (u v : I → Y) (t : I) :=
  if 2*t.val ≤ s.val then u (clip (2*t.val))
  else v (clip ((2*t.val-s.val)/(2-s.val)))

lemma join_start (s : I) (u v : I → Y) : join s u v 0 = u 0 := by
  have e : 2*(0:I).val = 0 := by norm_num
  rw [join,e,ite_eq_left s.property.1,clip_zero]

lemma join_end (s : I) (u v : I → Y) : join s u v 1 = v 1 := by
  have e : 2*(1:I).val = 2 := by norm_num
  have h : s.val < 2 := by linarith [s.property.2]
  rw [join,e,ite_eq_right (not_le.mpr h),div_self (sub_ne_zero.mpr h.ne'),clip_one]

lemma join_zero (u v : I → Y) (h : u 0 = v 0) (t : I) : join 0 u v t = v t := by
  rw [join]
  split
  · rename_i e
    change 2*t.val ≤ 0 at e
    have ht : t = 0 := Subtype.ext (show t.val = 0 by linarith [t.property.1])
    rw [ht,show 2*(0:I).val = 0 by norm_num,clip_zero,h]
  · rw [show (2*t.val-(0:I).val)/(2-(0:I).val) = t.val by
          change (2*t.val-0)/(2-0) = t.val
          ring,clip_val]

lemma join_fixed (s : I) {u v : I → Y} {y : Y}
    (a : ∀ t, u t = y) (b : ∀ t, v t = y) (t : I) : join s u v t = y := by
  unfold join
  split
  · exact a _
  · exact b _

lemma join_map {Z : Type} (f : Y → Z) (s : I) (u v : I → Y) (t : I) :
    f (join s u v t) = join s (f ∘ u) (f ∘ v) t := by
  unfold join
  split <;> rfl

lemma join_cont [TopologicalSpace X] [TopologicalSpace Y] {s : X → I} (hs : Continuous s) {u v : X → I → Y}
    (hu : Continuous (fun p : X × I => u p.1 p.2))
    (hv : Continuous (fun p : X × I => v p.1 p.2))
    (h : ∀ x, u x (s x) = v x 0) :
    Continuous (fun p : X × I => join (s p.1) (u p.1) (v p.1) p.2) := by
  have c : Continuous (fun p : X × I => 2*p.2.val) :=
    continuous_const.mul continuous_snd.subtype_val
  have d : Continuous (fun p : X × I => (s p.1).val) :=
    (hs.comp continuous_fst).subtype_val
  have e : Continuous (fun p : X × I => (2*p.2.val-(s p.1).val)/(2-(s p.1).val)) :=
    (c.sub d).div (continuous_const.sub d) (fun p => by linarith [(s p.1).property.2])
  have cc : Continuous clip := continuous_projIcc (h:=zero_le_one)
  exact (hu.comp (continuous_fst.prodMk (cc.comp c))).if_le
    (hv.comp (continuous_fst.prodMk (cc.comp e))) c d (fun p he => by
      change u p.1 (clip (2*p.2.val)) = v p.1 (clip ((2*p.2.val-(s p.1).val)/(2-(s p.1).val)))
      rw [he,clip_val,sub_self,zero_div,clip_zero,h])

end HaefligerThurston.Geometric.OrthoReduction
