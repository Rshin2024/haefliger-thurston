import CollarSobolev
import FactorRealAvailable

/-!
# The same factorization controls both norms

The exact homogeneous output is converted separately to a low uniform
gauge and to the total Sobolev norm of the original order. The second
estimate has no high-order shift.
-/

noncomputable section
namespace HaefligerThurston.Collar.Sobolev
open MeasureTheory Metric Set Rapid
open HaefligerThurston.Factor.Coordinates HaefligerThurston.Factor.Geometry
open HaefligerThurston.Factor.Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {n m : ℕ} {f : Space I → Space I} {g h : Diff (Space I)} {M : ℝ}

open HaefligerThurston.Factor HaefligerThurston.Factor.Concrete
open HaefligerThurston.Summation

structure UnitEstimate (μ : Measure (Space I)) (J : ℕ) where
  s : ℕ
  c : ℝ
  star : ℝ
  cut : ℕ → ℝ
  price : ℕ → ℝ
  pos : 0 < c ∧ 0 < star ∧ ∀ n, 0 < cut n ∧ 0 < price n
  factor : ∀ g : Diff (Space I), Inside g.val 1 → ∀ d : ℝ, 0 < d → d ≤ star →
    gauge g s ≤ c*d^17 → ∃ w : Summation.Word (Diff (Space I)),
      w.length ≤ J ∧ val w = g ∧ ∀ p ∈ w, Inside p.1.val 3 ∧ Inside p.2.val 3 ∧
        ∀ n, d ≤ cut n →
          gauge p.1 n ≤ price n*d ∧
          gauge p.2 n ≤ price n*gauge g (s+n)/d^8 ∧
          H μ (s+n) p.1 ≤ price n*d ∧
          H μ (s+n) p.2 ≤ price n*H μ (s+n) g/d^8

variable [Nonempty I]

lemma output_cost {s : ℕ} (hs : Module.finrank ℝ (Space I)+2 ≤ 2*s) (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ u : Disk (Space I),
      gauge u.val n ≤ B * N μ s n u ∧ H μ (s+n) u.val ≤ B * N μ s n u := by
  obtain ⟨K,hK,k⟩ := gauge_of_order μ hs n
  obtain ⟨P,_,p⟩ := disk_total μ (s+n)
  refine ⟨max K P,hK.trans (le_max_left _ _),fun u => ⟨?_,?_⟩⟩
  · exact (k u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (N_nn ..))
  · exact (p u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (N_nn ..))

lemma unit_estimate (u : Schedule) (hs : Module.finrank ℝ (Space I)+2 ≤ 2*u.s)
    (h : Factor.Jets.Available u (q μ u.s) (N μ u.s) (targets I)) :
    Nonempty (UnitEstimate μ (u.low+2*u.patches)) := by
  choose A hA ha using order_of_gauge μ
  choose B hB hb using output_cost μ hs
  have ap (n) := zero_lt_one.trans_le (hA n)
  have bp (n) := zero_lt_one.trans_le (hB n)
  let C := fun n => B n * u.bound n * A (u.s+n)
  have cp (n : ℕ) : 0 < C n := mul_pos (mul_pos (bp n) (u.bound_pos n)) (ap _)
  refine ⟨⟨u.s,u.c / A u.s,u.star,u.cut,C,⟨div_pos u.c_pos (ap _),u.star_pos,
    fun n => ⟨u.cut_pos n,cp n⟩⟩,?_⟩⟩
  intro g hg d hd hd' hsmall
  obtain ⟨Y,hY,hy⟩ := as_target g hg
  have hy' : N μ u.s 0 Y ≤ u.c*d^17 := by
    rw [N,Nat.add_zero]
    apply (ha u.s Y).trans
    rw [hY]
    apply (mul_le_mul_of_nonneg_left hsmall (ap _).le).trans
    exact le_of_eq (by have := ap u.s; field_simp)
  obtain ⟨_,_,_,_,factor⟩ := Factor.Jets.homogeneous_small_commutators μ (curry I) u
    (isCompact_closedBall (0:Space I) 1) subset_rfl hs one_target (N_one μ u.s) h
  obtain ⟨left,hleft,hl,hfactor⟩ := factor d hd hd'
  obtain ⟨w,hw,hfirst,_,hr⟩ := hfactor Y hy hy'
  refine ⟨w.map (fun z => (z.1.val,z.2.val)),?_,?_,?_⟩
  · rw [List.length_map,← hleft,← hfirst,List.length_map]
  · rw [val_forget,hw,hY]
  intro t ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
  refine ⟨z.1.property,z.2.property,?_⟩
  intro n hcut
  have hbn := (bp n).le
  have hup := (u.bound_pos n).le
  have he : z.1 ∈ left := by rw [← hfirst]; exact List.mem_map_of_mem hz
  have l : B n * N μ u.s n z.1 ≤ C n*d := by
    apply (mul_le_mul_of_nonneg_left (hl _ he n) hbn).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg hbn hup)
      (hA (u.s+n))) hd.le
  have r (a : ℝ) (e : N μ u.s n Y ≤ A (u.s+n)*a) :
      B n * N μ u.s n z.2 ≤ C n*a/d^8 := by
    apply (mul_le_mul_of_nonneg_left (hr z hz n hcut) hbn).trans
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left e hup) (by positivity : 0 ≤ d^8)) hbn).trans
    exact le_of_eq (by unfold C; ring)
  refine ⟨(hb n z.1).1.trans l,(hb n z.2).1.trans (r _ ?_),
    (hb n z.1).2.trans l,(hb n z.2).2.trans (r _ ?_)⟩
  · rw [← hY]
    exact ha _ Y
  · rw [← hY]
    exact (order_le_total μ le_rfl (displacement Y)).trans
      (le_mul_of_one_le_left (total_nn ..) (hA _))

end HaefligerThurston.Collar.Sobolev
