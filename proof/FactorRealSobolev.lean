import FactorRealConclusion

/-!
# The no-derivative-loss statement in displacement norms

The inhomogeneous norm is the sum of Euclidean ordered-derivative L²
norms through the specified order. The same order r appears on both
sides of the bound for each second entry. Every first entry is fixed
before the target, with a common support ball for the entire word.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data
open HaefligerThurston.Summation

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

def sobolev (r : ℕ) (g : Rapid.Diff (Space I)) := total μ r (Rapid.move g)

/-- A fixed-length commutator factorization without derivative loss.
The parameters and order thresholds are independent of the target.
The identity target can use identity second entries. -/
theorem small_commutators :
    ∃ (s J : ℕ) (c d : ℝ) (C cut : ℕ → ℝ),
      0 < s ∧ 0 < J ∧ 0 < c ∧ 0 < d ∧ cut s = d ∧ (∀ r, 0 < C r ∧ 0 < cut r) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d → ∃ first : List (Rapid.Diff (Space I)),
        first.length = J ∧
        (∀ A ∈ first, Rapid.Inside A.val 3 ∧ ∀ r, sobolev μ r A ≤ C r * δ) ∧
        ∀ Y : Rapid.Diff (Space I), Rapid.Inside Y.val 1 → sobolev μ s Y ≤ c*δ^17 →
        ∃ w : Summation.Word (Rapid.Diff (Space I)),
          val w = Y ∧ w.map Prod.fst = first ∧ w.length = J ∧
          (Y = 1 → ∀ z ∈ w, z.2 = 1) ∧
          ∀ z ∈ w, Rapid.Inside z.2.val 3 ∧
            ∀ r ≥ s, δ ≤ cut r → sobolev μ r z.2 ≤ C r * sobolev μ r Y / δ^8 := by
  obtain ⟨a⟩ := has_atlas (Space I)
  obtain ⟨u,hl,_,hs,h⟩ := available μ a
  obtain ⟨_,_,_,_,factor⟩ := Jets.homogeneous_small_commutators μ (curry I) u
    (isCompact_closedBall (0:Space I) 1) subset_rfl hs one_target (N_one μ u.s) h
  choose P hP hp using disk_total μ
  let C := fun r : ℕ => P (u.s+(r-u.s)) * u.bound (r-u.s)
  let cut := fun r : ℕ => u.cut (r-u.s)
  have hC (r : ℕ) : 0 < C r :=
    mul_pos (zero_lt_one.trans_le (hP _)) (u.bound_pos _)
  refine ⟨u.s,u.low+2*u.patches,u.c,u.star,C,cut,by have := u.order; omega,
    by omega,u.c_pos,u.star_pos,by simp [cut,u.cut_zero],
    fun r => ⟨hC r,u.cut_pos _⟩,?_⟩
  intro δ hd hd'
  obtain ⟨l,hlen,hfirst,hfactor⟩ := factor δ hd hd'
  refine ⟨l.map Subtype.val,by rw [List.length_map,hlen],?_,?_⟩
  · intro A hA
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hA
    refine ⟨v.property,?_⟩
    intro r
    let i := r-u.s
    have he : r ≤ u.s+i := by unfold i; omega
    apply (total_mono μ he (displacement v)).trans
    apply (hp _ v).trans
    exact (mul_le_mul_of_nonneg_left (hfirst v hv i)
      (zero_le_one.trans (hP _))).trans_eq (mul_assoc ..).symm
  · intro Y hY hsmall
    obtain ⟨g,hg,hg'⟩ := as_target Y hY
    have hz : N μ u.s 0 g ≤ u.c*δ^17 := by
      rw [N,Nat.add_zero,displacement,hg]
      exact (order_le_total μ le_rfl _).trans hsmall
    obtain ⟨w,hw,hleft,hid,hbound⟩ := hfactor g hg' hz
    refine ⟨w.map (fun z => (z.1.val,z.2.val)),by rw [val_forget,hw,hg],?_,?_,?_,?_⟩
    · rw [List.map_map,← hleft,List.map_map]
      rfl
    · rw [List.length_map,← hlen,← hleft,List.length_map]
    · intro hy z hm
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      exact congrArg Subtype.val (hid (Subtype.ext (hg.trans hy)) _ hv)
    · intro z hm
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      refine ⟨v.2.property,?_⟩
      intro r hr hδ
      let i := r-u.s
      have he : u.s+i = r := Nat.add_sub_of_le hr
      have hy : N μ u.s i g ≤ sobolev μ r Y := by
        rw [N,he,displacement,hg]
        exact order_le_total μ le_rfl _
      have hb := (hbound v hv i hδ).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hy (u.bound_pos _).le) (pow_nonneg hd.le _))
      have hh : sobolev μ r v.2.val ≤ P (u.s+i) * N μ u.s i v.2 := by
        rw [N,he]
        exact hp _ _
      apply hh.trans
      apply (mul_le_mul_of_nonneg_left hb (zero_le_one.trans (hP _))).trans
      change P (u.s+i) * (u.bound i * sobolev μ r Y / δ^8) ≤
        P (u.s+i) * u.bound i * sobolev μ r Y / δ^8
      exact le_of_eq (by ring)

end HaefligerThurston.Factor.Concrete
