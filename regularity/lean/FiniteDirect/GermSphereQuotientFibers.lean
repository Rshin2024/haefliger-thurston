import FiniteCritical.HurSphere

/-!
# Fibers of the radial map from a simplex

Its first coordinate recovers the amount subtracted from each
barycentric coordinate. Away from the tip the other coordinates
then recover the original point.
-/

noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval

variable {k : ℕ}

namespace Radial

lemma gain_zero_iff (t : S k) : gain t = 0 ↔ Rim t := by
  refine ⟨?_,gain_zero⟩
  intro e
  have z : cut (0,t) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by norm_num))).resolve_left
      (count_pos k).ne'
  have h : 0 < share 0 k := div_pos (by change (0:ℝ) < (1-0)/2; norm_num) (count_pos k)
  have u : least t = 0 := by
    change min (share 0 k) (least t) = 0 at z
    by_cases a : least t ≤ share 0 k
    · rwa [min_eq_right a] at z
    rw [min_eq_left (le_of_not_ge a)] at z
    exact (h.ne' z).elim
  obtain ⟨i,hi⟩ := least_eq t
  exact ⟨i,hi.symm.trans u⟩

lemma restore (t : S k) (i : Fin (k+1)) :
    t.val i = (core k t).val i * (1-used (0,t)) + cut (0,t) := by
  change t.val i = (t.val i-cut (0,t))/(1-used (0,t)) * (1-used (0,t)) + cut (0,t)
  rw [div_mul_cancel₀ _ (spare _).ne',sub_add_cancel]

lemma restore_unique {s t : S k} (h : gain s = gain t) (u : core k s = core k t) : s = t := by
  have e : used (0,s) = used (0,t) := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h
  have d : cut (0,s) = cut (0,t) := mul_left_cancel₀ (count_pos k).ne' e
  apply Subtype.ext
  funext i
  rw [restore s i,restore t i,u,e,d]

end Radial

open Radial

lemma project_fibers {s t : S k} (h : SphereGlue.project k s = SphereGlue.project k t) :
    s = t ∨ (Rim s ∧ Rim t) := by
  have h₀ : globe k s = globe k t := congrArg Subtype.val h
  have he : gain s = gain t := by
    have v := congrArg (fun z : S (k+1) => z.val 0) h₀
    change (globe k s).val 0 = (globe k t).val 0 at v
    rw [globe_zero,globe_zero] at v
    exact sub_right_injective v
  by_cases z : gain s = 0
  · exact Or.inr ⟨(gain_zero_iff _).mp z,(gain_zero_iff _).mp (he.symm.trans z)⟩
  left
  apply restore_unique he
  apply Subtype.ext
  funext i
  have v : (globe k s).val i.succ = (globe k t).val i.succ :=
    congrArg (fun u : S (k+1) => u.val i.succ) h₀
  rw [globe_succ,globe_succ,←he] at v
  exact mul_left_cancel₀ z v

lemma project_fibers_iff (s t : S k) :
    SphereGlue.project k s = SphereGlue.project k t ↔ s = t ∨ (Rim s ∧ Rim t) := by
  refine ⟨project_fibers,?_⟩
  rintro (rfl|⟨a,b⟩)
  · rfl
  exact Subtype.ext ((globe_vertex_eq s a).trans (globe_vertex_eq t b).symm)

end FiniteOrderTools.Hur

