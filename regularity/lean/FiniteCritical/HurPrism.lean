import FiniteCritical.HurFaces

/-! A concrete deformation retraction onto the bottom and sides of
a simplex prism. We subtract the smallest common coordinate increment,
bounded also by the height divided by twice the number of vertices. -/
noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval
variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}

namespace Prism

abbrev L (k : ℕ) := (k : ℝ) + 1
abbrev Edge (k : ℕ) := {p : I × S k // p.1 = 0 ∨ Rim p.2}

def cut (p : I × S k) : ℝ :=
  min (p.1.val / (2*L k)) (Finset.univ.inf' Finset.univ_nonempty p.2.val)

@[fun_prop] lemma cut_cont : Continuous (cut (k:=k)) := by
  have h : Continuous (Finset.univ.inf' Finset.univ_nonempty
      (fun (i : Fin (k+1)) (p : I × S k) => p.2.val i)) :=
    Continuous.finset_inf' _ (fun i _ => (continuous_apply _).comp continuous_snd.subtype_val)
  apply Continuous.min (by fun_prop)
  convert h using 1
  ext p
  rw [Finset.inf'_apply]

lemma cut_nonneg (p : I × S k) : 0 ≤ cut p :=
  le_min (by unfold L; exact div_nonneg p.1.property.1 (by positivity))
    (Finset.le_inf' _ _ fun i _ => p.2.property.1 i)

lemma cut_le (p : I × S k) (i : Fin (k+1)) : cut p ≤ p.2.val i :=
  (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))

lemma cut_le_height (p : I × S k) : 2*L k * cut p ≤ p.1.val := by
  rw [mul_comm]
  exact (le_div_iff₀ (show 0 < 2 * L k by unfold L; positivity)).mp (min_le_left _ _)

lemma denom (p : I × S k) : 0 < 1 - L k * cut p := by
  linarith only [cut_le_height p,p.1.property.2]

def time (p : I × S k) : I := ⟨p.1.val - 2*L k * cut p, sub_nonneg.mpr (cut_le_height p),
  (sub_le_self _ (mul_nonneg (by unfold L; positivity) (cut_nonneg p))).trans p.1.property.2⟩
def shell (p : I × S k) : S k :=
  ⟨fun i => (p.2.val i - cut p) / (1 - L k * cut p),
    fun i => div_nonneg (sub_nonneg.mpr (cut_le p i)) (denom p).le,by
      simp only [div_eq_mul_inv]
      rw [←Finset.sum_mul,Finset.sum_sub_distrib,p.2.property.2,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,←div_eq_mul_inv]
      exact div_self (denom p).ne'⟩

lemma on_edge (p : I × S k) : time p = 0 ∨ Rim (shell p) := by
  rcases le_total (p.1.val / (2*L k)) (Finset.univ.inf' Finset.univ_nonempty p.2.val) with h|h
  · left
    apply Subtype.ext
    change p.1.val - 2*L k * cut p = 0
    rw [cut,min_eq_left h,mul_div_cancel₀ _ (by unfold L; positivity), sub_self]
  right
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p.2.val
  refine ⟨i,?_⟩
  change (p.2.val i - cut p) / _ = 0
  rw [cut,min_eq_right h,hi,sub_self,zero_div]

def retract (k : ℕ) : C(I × S k,Edge k) :=
  ⟨fun p => ⟨(time p,shell p),on_edge p⟩,by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · unfold time
      fun_prop
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact Continuous.div (((continuous_apply _).comp continuous_snd.subtype_val).sub cut_cont) (by fun_prop) (fun p => (denom p).ne')⟩

lemma retract_fixed (p : Edge k) : retract k p.val = p := by
  have hc : cut p.val = 0 := by
    apply le_antisymm _ (cut_nonneg p.val)
    rcases p.property with h|⟨i,hi⟩
    · unfold cut
      simp [h]
    exact (cut_le p.val i).trans hi.le
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (show p.val.1.val - 2*L k * cut p.val = p.val.1.val by simp [hc])
  apply Subtype.ext
  funext i
  change (p.val.2.val i - cut p.val) / (1 - L k * cut p.val) = p.val.2.val i
  simp [hc]

end Prism

end FiniteOrderTools.Hur
