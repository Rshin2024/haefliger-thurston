import FactorRealEmbedding

/-!
# Passing the homogeneous small-commutator conclusion to Rapid.Estimate

The original order-s input is measured by its gauge, every output order
n uses input order s+n, and both entries of every commutator have support
in the same ball of radius three.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates
open HaefligerThurston.Summation

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

def targets (I : Type) [Fintype I] : Set (Disk (Space I)) :=
  {Y | WithinOne (displacement Y)}

omit [DecidableEq I] in
lemma one_target : (1 : Disk (Space I)) ∈ targets I := by
  change WithinOne (displacement (1:Disk (Space I)))
  rw [displacement_one]
  exact fun _ _ => rfl

omit [DecidableEq I] in
lemma as_target (g : Rapid.Diff (Space I)) (h : Rapid.Inside g.val 1) :
    ∃ Y : Disk (Space I), Y.val = g ∧ Y ∈ targets I := by
  have h₃ : Rapid.Inside g.val 3 := fun x hx => h x (by linarith)
  refine ⟨⟨g,h₃⟩,rfl,?_⟩
  exact fun x hx => sub_eq_zero.mpr (h x hx)

omit [DecidableEq I] in
lemma val_forget (w : List (Disk (Space I) × Disk (Space I))) :
    val (w.map (fun z => (z.1.val,z.2.val))) = (Factor.Word.word w).val := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rcases z with ⟨A,V⟩
    rw [List.map_cons,val,ih,Factor.Word.word]
    rfl

variable [Nonempty I]

/-- Only the existing small-commutator availability hypothesis is used.
There is no separate hypothesis about transferring norms or supports. -/
theorem rapid_estimate (u : Schedule) (hs : Module.finrank ℝ (Space I)+2 ≤ 2*u.s)
    (h : Jets.Available u (q μ u.s) (N μ u.s) (targets I)) :
    Nonempty (Rapid.Estimate (Space I) 1 (u.low+2*u.patches)) := by
  choose A hA ha using order_of_gauge μ
  choose B hB hb using gauge_of_order μ hs
  have ap (n) := zero_lt_one.trans_le (hA n)
  have bp (n) := zero_lt_one.trans_le (hB n)
  let C := fun n => B n * u.bound n * A (u.s+n)
  have cp (n : ℕ) : 0 < C n := mul_pos (mul_pos (bp n) (u.bound_pos n)) (ap _)
  have hc : 0 < u.c / A u.s := div_pos u.c_pos (ap _)
  refine ⟨⟨u.s,3,u.c / A u.s,u.star,fun n => u.s+n,u.cut,C,
    ⟨hc,u.star_pos,fun n => ⟨u.cut_pos n,cp n⟩⟩,?_⟩⟩
  intro g hg d hd hd' hsmall
  obtain ⟨Y,hY,hy⟩ := as_target g (by simpa only [Nat.cast_one] using hg)
  have hy' : N μ u.s 0 Y ≤ u.c*d^17 := by
    rw [N,Nat.add_zero]
    apply (ha u.s Y).trans
    rw [hY]
    apply (mul_le_mul_of_nonneg_left hsmall (ap _).le).trans
    exact le_of_eq (by have := ap u.s; field_simp)
  obtain ⟨_,_,_,_,factor⟩ := Jets.homogeneous_small_commutators μ (curry I) u
    (isCompact_closedBall (0:Space I) 1) subset_rfl hs one_target (N_one μ u.s) h
  obtain ⟨left,hleft,hl,hfactor⟩ := factor d hd hd'
  obtain ⟨w,hw,hfirst,_,hr⟩ := hfactor Y hy hy'
  refine ⟨w.map (fun z => (z.1.val,z.2.val)),?_,?_,?_⟩
  · rw [List.length_map,← hleft,← hfirst,List.length_map]
  · rw [val_forget,hw,hY]
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    refine ⟨z.1.property,z.2.property,?_⟩
    intro n hcut
    have hbn := (bp n).le
    have hup := (u.bound_pos n).le
    have hap := (ap (u.s+n)).le
    have he : z.1 ∈ left := by rw [← hfirst]; exact List.mem_map_of_mem hz
    constructor
    · apply (hb n z.1).trans
      apply (mul_le_mul_of_nonneg_left (hl _ he n) hbn).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg hbn hup)
        (hA (u.s+n))) hd.le
    · apply (hb n z.2).trans
      apply (mul_le_mul_of_nonneg_left (hr z hz n hcut) hbn).trans
      have hu : N μ u.s n Y ≤ A (u.s+n) * Rapid.gauge g (u.s+n) := by
        rw [← hY]
        exact ha _ Y
      apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu hup) (by positivity : 0 ≤ d^8)) hbn).trans
      exact le_of_eq (by unfold C; ring)

end HaefligerThurston.Factor.Concrete
