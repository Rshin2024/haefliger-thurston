import HigherRealTorusSupport

/-! Smooth scalar cutoffs and partitions on the lattice quotient.
Only sufficiently small individual bumps need a flat chart. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Smooth Prefix.Phase Set Metric

variable {ι : Type} [Fintype ι] {b : Frame ι} {r R : ℝ}

lemma small_cutoff (z : Flat b) (hr : 0 < r) (hrR : r < R) (hR : R < rad b) :
    ∃ f : Fun ι, Periodic b f.val ∧
      (∀ x, dist (π b x) z ≤ r → value x f = 1) ∧
      ∀ x, R ≤ dist (π b x) z → value x f = 0 := by
  obtain ⟨c,rfl⟩ := surj_π b z
  let f := bump c hr hrR
  have hf : f ∈ disk c R := (skirt c hr hrR).outer
  have hp := hr.trans hrR
  refine ⟨_,wrap_periodic b c hp hR f,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hd⟩ := lift_closed b (hrR.trans hR) hx
    change (wrap b c hp hR f).val x = _
    rw [← same_fiber (wrap_periodic b c hp hR _) hy,wrap_on hp hR hf (hd.trans hrR.le)]
    exact bump_on c hr hrR hd
  · intro x hx
    change (wrap b c hp hR f).val x = _
    rcases hx.eq_or_lt with e|e
    · obtain ⟨y,hy,hd⟩ := lift_closed b hR e.ge
      have he : R ≤ dist y c := e.trans_le (by rw [← hy];exact dist_π b y c)
      rw [← same_fiber (wrap_periodic b c hp hR _) hy,wrap_on hp hR hf hd]
      exact bump_off c hr hrR he
    · exact off (wrap_mem hp hR hf) (mt mem_closedBall.mp (not_le.mpr e))

set_option maxHeartbeats 450000 in
theorem cutoff (z : Flat b) (hrR : r < R) :
    ∃ f : Fun ι, Periodic b f.val ∧
      (∀ x, dist (π b x) z ≤ r → value x f = 1) ∧
      ∀ x, R ≤ dist (π b x) z → value x f = 0 := by
  classical
  let s := min (rad b) (R-r) / 2
  have hs : 0 < s := half_pos (lt_min (rad_pos b) (sub_pos.mpr hrR))
  have hsr : s < rad b := by
    unfold s; linarith [min_le_left (rad b) (R-r),rad_pos b]
  have hst : s+r < R := by
    unfold s; linarith [min_le_right (rad b) (R-r)]
  have h₀ := half_pos hs
  have h₁ := half_lt_self hs
  have hc := (compact b).of_isClosed_subset isClosed_closedBall
    (subset_univ (closedBall z r))
  obtain ⟨S,hS,hfin,cover⟩ := hc.finite_cover_balls h₀
  let _ := hfin.fintype
  choose v hv hv₁ hv₀ using fun i : S => small_cutoff i.val h₀ h₁ hsr
  let f : Fun ι := 1 - ∏ i, (1 - v i)
  have he (x : Space ι) : value x f = 1 - ∏ i, (1 - value x (v i)) := by
    simp [f]
  refine ⟨f,?_,?_,?_⟩
  · intro w x
    change value (w.val+x) f = value x f
    rw [he,he]
    congr 1
    exact Finset.prod_congr rfl fun i _ => congrArg (1-·) (hv i w x)
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (mem_closedBall.mpr hx))
    obtain ⟨hI,hx'⟩ := mem_iUnion.mp hi
    let j : S := ⟨i,hI⟩
    have e : value x (v j) = 1 := hv₁ j x (mem_ball.mp hx').le
    have hz : ∏ t : S, (1 - value x (v t)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [e,sub_self])
    rw [he,hz,sub_zero]
  · intro x hx
    rw [he]
    have hw (i : S) : s ≤ dist (π b x) i.val := by
      have hi := mem_closedBall.mp (hS i.property)
      linarith [dist_triangle (π b x) i.val z]
    simp only [fun i => hv₀ i x (hw i),sub_zero,Finset.prod_const_one,sub_self]

lemma centers (b : Frame ι) (hr : 0 < r) : ∃ m : ℕ, ∃ c : Fin m → Flat b,
    ∀ z, ∃ i, dist z (c i) < r := by
  classical
  obtain ⟨S,_,hf,h⟩ := (compact b).finite_cover_balls hr
  let _ := hf.fintype
  let e := Fintype.equivFin S
  refine ⟨_,fun i => (e.symm i).val,fun z => ?_⟩
  obtain ⟨x,hx⟩ := mem_iUnion.mp (h (mem_univ z))
  obtain ⟨hi,hz⟩ := mem_iUnion.mp hx
  exact ⟨e ⟨x,hi⟩,by simpa using (show dist z ((⟨x,hi⟩:S).val) < r from mem_ball.mp hz)⟩

end HaefligerThurston.TorusJets
