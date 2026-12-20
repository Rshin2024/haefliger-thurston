import FiniteDirect.GermSphereQuotientCore

/-!
# The simplex with boundary collapsed maps onto the next simplex boundary

The first coordinate determines one minus the remaining mass.
Normalize the other coordinates by this mass unless it is zero.
At zero mass any point of the original rim is a preimage.
-/

noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval

variable {k : ℕ}

open Radial

namespace SphereGlue

lemma rim_nonempty (h : 0 < k) : ∃ u : S k, Rim u := by
  let i : Fin (k+1) := ⟨1,by omega⟩
  have hi : i ≠ 0 := by
    intro e
    have a := congrArg Fin.val e
    change (1:ℕ) = 0 at a
    omega
  refine ⟨stdSimplex.vertex 0,i,?_⟩
  change (Pi.single 0 1 : Fin (k+1) → ℝ) i = 0
  exact Pi.single_eq_of_ne hi _

lemma split_tail (h : 0 < k) (z : S (k+1)) (hz : Rim z) :
    ∃ (b : ℝ) (u : S k), 0 ≤ b ∧ b ≤ 1 ∧ (b = 1 ∨ Rim u) ∧
      1-b = z.val 0 ∧ ∀ i, b * u.val i = z.val i.succ := by
  let b := ∑ i : Fin (k+1), z.val i.succ
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => z.property.1 i.succ
  have e : z.val 0 + b = 1 := (Fin.sum_univ_succ _).symm.trans z.property.2
  have cap : b ≤ 1 := (le_add_of_nonneg_left (z.property.1 0)).trans e.le
  have first : 1-b = z.val 0 := sub_eq_iff_eq_add.mpr e.symm
  by_cases q : b = 0
  · obtain ⟨u,hu⟩ := rim_nonempty h
    refine ⟨b,u,hb,cap,Or.inr hu,first,?_⟩
    intro i
    have a : z.val i.succ ≤ b :=
      Finset.single_le_sum (f:=fun j : Fin (k+1) => z.val j.succ)
        (fun j _ => z.property.1 _) (Finset.mem_univ i)
    rw [q,zero_mul]
    exact le_antisymm (z.property.1 _) (a.trans_eq q)
  have hs : ∑ i : Fin (k+1), z.val i.succ / b = 1 := by
    simp only [div_eq_mul_inv,←Finset.sum_mul]
    exact mul_inv_cancel₀ q
  let u : S k :=
    ⟨fun i => z.val i.succ / b,fun i => div_nonneg (z.property.1 _) hb,hs⟩
  refine ⟨b,u,hb,cap,?_,first,fun i => mul_div_cancel₀ _ q⟩
  obtain ⟨i,hi⟩ := hz
  cases i using Fin.cases with
  | zero =>
    left
    exact (zero_add b).symm.trans ((congrArg (· + b) hi.symm).trans e)
  | succ i =>
    right
    refine ⟨i,?_⟩
    change z.val i.succ / b = 0
    rw [hi,zero_div]

end SphereGlue

lemma project_surjective (h : 0 < k) : Function.Surjective (SphereGlue.project k) := by
  rintro ⟨z,hz⟩
  obtain ⟨b,u,h₀,h₁,a,e,f⟩ := SphereGlue.split_tail h z hz
  refine ⟨inflate u h₀ h₁,Subtype.ext ?_⟩
  change globe k (inflate u h₀ h₁) = z
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => rw [globe_zero,gain_inflate u h₀ h₁ a,e]
  | succ i => rw [globe_succ,gain_inflate u h₀ h₁ a,core_inflate u h₀ h₁ a,f]

lemma project_quotient (h : 0 < k) : Topology.IsQuotientMap (SphereGlue.project k) :=
  .of_surjective_continuous (project_surjective h) (SphereGlue.project k).continuous

lemma project_time_quotient (h : 0 < k) :
    Topology.IsQuotientMap (fun z : I × S k => (z.1,SphereGlue.project k z.2)) := by
  refine .of_surjective_continuous ?_
    (continuous_fst.prodMk ((SphereGlue.project k).continuous.comp continuous_snd))
  rintro ⟨r,y⟩
  obtain ⟨t,rfl⟩ := project_surjective h y
  exact ⟨(r,t),rfl⟩

end FiniteOrderTools.Hur

