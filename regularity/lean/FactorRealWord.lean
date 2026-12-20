import FactorRealStep
import CompactGroup

/-!
# Exact words for a sequence of partial products

The j-th entry is recorded in increasing order. Products of its second
entries and of their conjugates both act in decreasing order.
-/

noncomputable section
namespace HaefligerThurston.Factor
open List

namespace Word
variable {G : Type*} [Group G] {m : ℕ}

lemma entry_drop {X : Type*} (f : Fin m → X) (i : Fin m) :
    (ofFn f).drop i.val = f i :: (ofFn f).drop (i.val+1) := by
  rw [drop_eq_getElem_cons (show i.val < (ofFn f).length by simp),List.getElem_ofFn]

lemma suffix_index {X : Type*} (f : Fin m → X) {z : X} {t : List X}
    (h : z :: t <:+ ofFn f) :
    ∃ i : Fin m, z = f i ∧ t = (ofFn f).drop (i.val+1) := by
  obtain ⟨s,hs⟩ := h
  have he : (ofFn f).drop s.length = z :: t := by rw [← hs,drop_left]
  have hi : s.length < m := by
    have e := congrArg List.length hs
    simp only [length_append,length_cons,length_ofFn] at e
    omega
  let i : Fin m := ⟨s.length,hi⟩
  exact ⟨i,List.cons.inj (he.symm.trans (entry_drop f i))⟩

lemma fragments_drop (f : Fin m → G × G) (Q : Fin (m+1) → G)
    (h : ∀ i, (f i).2 * Q i.castSucc = Q i.succ) (j : Fin (m+1)) :
    fragments ((ofFn f).drop j.val) * Q j = Q (Fin.last m) := by
  induction j using Fin.reverseInduction with
  | last => rw [Fin.val_last,drop_eq_nil_of_le (by simp),fragments,one_mul]
  | cast i ih =>
    rw [Fin.val_castSucc,entry_drop]
    change fragments ((ofFn f).drop (i.val+1)) * (f i).2 * Q i.castSucc = _
    rw [mul_assoc,h]
    exact ih

lemma expanded_drop (f : Fin m → G × G) (P : Fin (m+1) → G)
    (h : ∀ i, ((f i).1 * (f i).2 * (f i).1⁻¹) * P i.castSucc = P i.succ)
    (j : Fin (m+1)) :
    expanded ((ofFn f).drop j.val) * P j = P (Fin.last m) := by
  induction j using Fin.reverseInduction with
  | last => rw [Fin.val_last,drop_eq_nil_of_le (by simp),expanded,one_mul]
  | cast i ih =>
    rw [Fin.val_castSucc,entry_drop]
    change expanded ((ofFn f).drop (i.val+1)) * ((f i).1 * (f i).2 * (f i).1⁻¹) *
      P i.castSucc = _
    rw [mul_assoc,h]
    exact ih

lemma suffix_product (f : Fin m → G × G) (Q : Fin (m+1) → G)
    (h : ∀ i, (f i).2 * Q i.castSucc = Q i.succ)
    {A V : G} {t : List (G × G)} (hs : (A,V) :: t <:+ ofFn f) :
    ∃ i : Fin m, A = (f i).1 ∧ fragments t = Q (Fin.last m) * (Q i.succ)⁻¹ ∧
      fragments t * V = Q (Fin.last m) * (Q i.castSucc)⁻¹ := by
  obtain ⟨i,he,ht⟩ := suffix_index f hs
  have he' : V = (f i).2 := congrArg Prod.snd he
  refine ⟨i,congrArg Prod.fst he,?_,?_⟩
  · rw [ht,← fragments_drop f Q h i.succ,mul_inv_cancel_right]
    rfl
  · rw [ht,he',← fragments_drop f Q h i.castSucc,mul_inv_cancel_right,Fin.val_castSucc,entry_drop]
    rfl

lemma tame_of_suffix (f : Fin m → G × G) (Q : Fin (m+1) → G)
    (h : ∀ i, (f i).2 * Q i.castSucc = Q i.succ)
    {N : G → ℝ} {K H : ℝ} (hn : ∀ g, 0 ≤ N g) (hk : 0 ≤ K)
    (ht : ∀ i : Fin m, N (Q (Fin.last m) * (Q i.castSucc)⁻¹) ≤ K * H)
    (hc : ∀ i : Fin m, N ((f i).1 * (Q (Fin.last m) * (Q i.castSucc)⁻¹) * (f i).1⁻¹) ≤
      K * N (Q (Fin.last m) * (Q i.castSucc)⁻¹)) : Tame N K H (ofFn f) := by
  intro A V t hs
  obtain ⟨i,hA,_,hv⟩ := suffix_product f Q h hs
  rw [hv,hA]
  exact ⟨(ht i).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hn _)) hk),hc i⟩

end Word

namespace Concrete
open Rapid MeasureTheory Metric Coordinates
open scoped ContDiff

/-- The group has one fixed support ball, also for inverses. -/
def diskGroup (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Subgroup (Diff E) where
  carrier := {g | Inside g.val 3}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh
    have e := Inside.mul (show Inside g.val 3 from hg) (show Inside h.val 3 from hh)
    rw [max_self] at e
    exact e
  inv_mem' := fun hg => Inside.inv hg

abbrev Disk (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := ↥(diskGroup E)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fromHomeo (F : E ≃ₜ E) (hs : ContDiff ℝ ∞ (⇑F)) (hi : ContDiff ℝ ∞ (⇑F.symm))
    (hk : ∀ x, 3 < ‖x‖ → F x = x) : Disk E := ⟨⟨F.toEquiv,hs,hi,3,hk⟩,hk⟩

def displacement (u : Disk E) : E → E := Rapid.move u.val
lemma displacement_apply (u : Disk E) (x : E) : displacement u x = u • x - x := rfl
lemma displacement_smooth (u : Disk E) : ContDiff ℝ ∞ (displacement u) := Rapid.smooth_move _
lemma displacement_support (u : Disk E) (x : E) (hx : 3 < ‖x‖) : displacement u x = 0 :=
  sub_eq_zero.mpr (u.property x hx)

lemma displacement_one : displacement (1 : Disk E) = 0 := by
  funext x
  rw [displacement_apply,one_smul,sub_self,Pi.zero_apply]

lemma disk_ext {u v : Disk E} (h : ∀ x : E, u • x = v • x) : u = v :=
  FaithfulSMul.eq_of_smul_eq_smul (α := E) h

def rep (f : E → E) : Disk E := by
  classical
  exact if h : ∃ u : Disk E, displacement u = f then h.choose else 1

lemma rep_eq {f : E → E} (u : Disk E) (h : ∀ x : E, x + f x = u • x) : rep f = u := by
  classical
  have he : displacement u = f := by
    funext x
    rw [displacement_apply,← h,add_sub_cancel_left]
  have hu : ∃ u : Disk E, displacement u = f := ⟨u,he⟩
  rw [rep,dite_eq_left hu]
  apply disk_ext
  intro x
  have e := congrFun (hu.choose_spec.trans he.symm) x
  rw [displacement_apply,displacement_apply] at e
  exact sub_left_inj.mp e

variable {I : Type} [Fintype I] [DecidableEq I] (μ : Measure (Space I))
def N (s i : ℕ) (u : Disk (Space I)) := orderNorm μ (s+i) (displacement u)
lemma N_nn (s i : ℕ) (u : Disk (Space I)) : 0 ≤ N μ s i u := order_nn ..
lemma N_one (s i : ℕ) : N μ s i 1 = 0 := by rw [N,displacement_one,order_zero]

end Concrete
end HaefligerThurston.Factor
