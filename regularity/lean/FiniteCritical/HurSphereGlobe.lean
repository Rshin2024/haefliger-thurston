import FiniteCritical.HurSphereRadial

/-!
A simplex projected from its center into the boundary of the next
simplex. The outer half of the radius sweeps out the side faces.
-/

noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval

variable {k : ℕ}

namespace Radial

def start (k : ℕ) : C(S k,I × S k) :=
  (ContinuousMap.const _ 0).prodMk (ContinuousMap.id _)

def core (k : ℕ) : C(S k,S k) := (push k).comp (start k)

def gain (t : S k) := 2 * used (0,t)

lemma gain_nn (t : S k) : 0 ≤ gain t := mul_nonneg (by norm_num) (used_nn _)

lemma gain_le (t : S k) : gain t ≤ 1 := by
  have e : used (0,t) ≤ (1-(0:ℝ))/2 := used_cap _
  unfold gain
  linarith

lemma gain_cont (k : ℕ) : Continuous (gain (k:=k)) :=
  continuous_const.mul ((used_cont k).comp (start k).continuous)

lemma gain_zero {t : S k} (ht : Rim t) : gain t = 0 := by
  rw [gain,used,cut_zero _ ht,mul_zero,mul_zero]

lemma core_rim {t : S k} (h : gain t ≠ 1) : Rim (core k t) := by
  apply push_boundary (0,t)
  apply min_eq_right
  by_contra! h'
  have e : cut (0,t) = share 0 k := min_eq_left h'.le
  apply h
  rw [gain,used,e,share_mul]
  change (2:ℝ)*((1-0)/2) = 1
  norm_num

def cone (t : S k) : Fin (k+2) → ℝ :=
  Fin.cons (α := fun _ => ℝ) (1-gain t) (fun i => gain t * (core k t).val i)

lemma cone_zero (t : S k) : cone t 0 = 1 - gain t := Fin.cons_zero _ _

lemma cone_succ (t : S k) (i : Fin (k+1)) :
    cone t i.succ = gain t * (core k t).val i := Fin.cons_succ _ _ _

lemma cone_nn (t : S k) (i : Fin (k+2)) : 0 ≤ cone t i := by
  cases i using Fin.cases with
  | zero => rw [cone_zero];exact sub_nonneg.mpr (gain_le _)
  | succ i => rw [cone_succ];exact mul_nonneg (gain_nn _) ((core k t).property.1 _)

lemma cone_sum (t : S k) : ∑ i, cone t i = 1 := by
  rw [Fin.sum_univ_succ,cone_zero]
  simp only [cone_succ,←Finset.mul_sum,(core k t).property.2,mul_one,sub_add_cancel]

lemma cone_cont (k : ℕ) : Continuous (cone (k:=k)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [cone_zero]
    exact continuous_const.sub (gain_cont _)
  | succ i =>
    simp only [cone_succ]
    exact (gain_cont _).mul ((continuous_apply i).comp
      (continuous_subtype_val.comp (core k).continuous))

end Radial

open Radial

def globe (k : ℕ) : C(S k,S (k+1)) :=
  ⟨fun t => ⟨cone t,cone_nn t,cone_sum t⟩,(cone_cont k).subtype_mk _⟩

lemma globe_zero (t : S k) : (globe k t).val 0 = 1 - gain t := cone_zero t

lemma globe_succ (t : S k) (i : Fin (k+1)) :
    (globe k t).val i.succ = gain t * (core k t).val i := cone_succ t i

lemma globe_rim (k : ℕ) (t : S k) : Rim (globe k t) := by
  by_cases h : gain t = 1
  · exact ⟨0,by rw [globe_zero,h,sub_self]⟩
  obtain ⟨i,e⟩ := core_rim h
  exact ⟨i.succ,by rw [globe_succ,e,mul_zero]⟩

lemma globe_vertex (t : S k) (ht : Rim t) : (globe k t).val 0 = 1 := by
  rw [globe_zero,gain_zero ht,sub_zero]

lemma globe_vertex_eq (t : S k) (ht : Rim t) :
    globe k t = stdSimplex.vertex 0 := by
  apply Subtype.ext
  funext i
  change (globe k t).val i = (Pi.single 0 1 : Fin (k+2) → ℝ) i
  cases i using Fin.cases with
  | zero => rw [globe_vertex t ht,Pi.single_eq_same]
  | succ i => rw [globe_succ,gain_zero ht,zero_mul,Pi.single_eq_of_ne (Fin.succ_ne_zero i)]

lemma globe_face_zero {t : S k} (ht : gain t = 1) :
    globe k t = insert 0 (core k t) := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => rw [globe_zero,ht,sub_self,insert_zero]
  | succ i =>
    rw [globe_succ,ht,one_mul]
    simpa only [Fin.zero_succAbove] using (insert_other 0 (core k t) i).symm

end FiniteOrderTools.Hur

