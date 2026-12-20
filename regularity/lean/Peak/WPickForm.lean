import Peak.PForm

/-! Enlarge the uniform control parameter and pad a mask template with unused actors. -/
noncomputable section
namespace Peak
open FiniteOrderTools.Rapid

variable {d : Shape} {n J J' : ℕ} {C C' : ℝ} {G : Grid d n} {W : Weight d}

private lemma pick_ctrl_one (hC : 0 ≤ C) : ctrl C (1 : D d) := by
  have h : Critical.Small (d.d + 1) C C (1 : D d) := by
    refine ⟨Critical.Shift.Supported.one _, contDiff_id, contDiff_id, ?_⟩
    change Size ((id : E d → E d) - id) (d.d + 1) C
    rw [sub_self]
    intro x i _
    rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact hC
  exact ⟨h,h⟩

private def pick_restrict (hj : J ≤ J') (z : Features J') : Features J :=
  (fun i => z.1 (Fin.castLE hj i),
   fun p => z.2.1 (Fin.castLE hj p.1, Fin.castLE hj p.2), z.2.2)

private lemma pick_restrict_dist (hj : J ≤ J') (z z' : Features J') :
    dist (pick_restrict hj z) (pick_restrict hj z') ≤ dist z z' := by
  simp only [pick_restrict, Prod.dist_eq]
  refine max_le_max ?_ (max_le_max ?_ le_rfl)
  · exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist z.1 z'.1 (Fin.castLE hj i)
  · exact (dist_pi_le_iff dist_nonneg).mpr fun p =>
      dist_le_pi_dist z.2.1 z'.2.1 (Fin.castLE hj p.1, Fin.castLE hj p.2)

theorem Form.mono (h : Form G C J W) (hc : C ≤ C') (hj : J ≤ J') : Form G C' J' W := by
  obtain ⟨F,H,hF,hH,hLip,hW⟩ := h
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hH 0)
  let F' : Fin J' → D d := fun j => if h : j.val < J then F ⟨j.val,h⟩ else 1
  have he (j : Fin J) : F' (Fin.castLE hj j) = F j := by
    simp [F', j.isLt]
  refine ⟨F', H ∘ pick_restrict hj, ?_, fun z => (hH _).trans hc, ?_, ?_⟩
  · intro j
    dsimp only [F']
    split
    · exact ⟨(hF _).1.mono hc hc, (hF _).2.mono hc hc⟩
    · exact pick_ctrl_one (h0.trans hc)
  · intro z z'
    exact (hLip _ _).trans (mul_le_mul hc (pick_restrict_dist hj z z')
      dist_nonneg (h0.trans hc))
  · intro k y
    rw [hW]
    simp only [Function.comp_apply, pick_restrict, he]

theorem Form.one (G : Grid d n) (J : ℕ) (hC : 1 ≤ C) : Form G C J 1 := by
  have hc := zero_le_one.trans hC
  refine ⟨fun _ => 1, fun _ => 1, fun _ => pick_ctrl_one hc, ?_, ?_, fun _ _ => rfl⟩
  · intro z
    rwa [abs_one]
  · intro z z'
    rw [sub_self, abs_zero]
    exact mul_nonneg hc dist_nonneg

theorem Form.unit (G : Grid d n) : Form G 1 0 1 := Form.one G _ le_rfl

end Peak
