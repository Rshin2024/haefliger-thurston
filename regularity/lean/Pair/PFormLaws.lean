import Pair.PForm
import Pair.FTotal
import Pair.CEntry

/-! Restricting to the original actor coordinates preserves all translated
features and the independent frequency when padding with identities. -/
noncomputable section
namespace HTPair
open FiniteOrderTools.Rapid

variable {d : Shape} {n J J' : ℕ} {C C' : ℝ} {G : Grid d n} {W : Mask d}

private lemma pick_ctrl_one (hC : 0 ≤ C) : ctrl C (1 : D d) := by
  have h : Critical.Small (d.d + 1) C C (1 : D d) := by
    refine ⟨Critical.Shift.Supported.one _, contDiff_id, contDiff_id, ?_⟩
    change Size ((id : E d → E d) - id) (d.d + 1) C
    rw [sub_self]
    intro x i _
    rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact hC
  exact ⟨h, h⟩

private def pick_restrict (hj : J ≤ J') (z : OldFeatures d J') : OldFeatures d J :=
  (fun i => z.1 (Fin.castLE hj i),
   fun p => z.2.1 (Fin.castLE hj p.1, Fin.castLE hj p.2),
   fun p => z.2.2.1 (Fin.castLE hj p.1, Fin.castLE hj p.2),
   fun p => z.2.2.2 (Fin.castLE hj p.1, Fin.castLE hj p.2))

private lemma pick_restrict_dist (hj : J ≤ J') (z z' : OldFeatures d J') :
    dist (pick_restrict hj z) (pick_restrict hj z') ≤ dist z z' := by
  simp only [pick_restrict, Prod.dist_eq]
  refine max_le_max ?_ (max_le_max ?_ (max_le_max ?_ ?_))
  · exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist z.1 z'.1 (Fin.castLE hj i)
  · exact (dist_pi_le_iff dist_nonneg).mpr fun p =>
      dist_le_pi_dist z.2.1 z'.2.1 (Fin.castLE hj p.1, Fin.castLE hj p.2)
  · exact (dist_pi_le_iff dist_nonneg).mpr fun p =>
      dist_le_pi_dist z.2.2.1 z'.2.2.1 (Fin.castLE hj p.1, Fin.castLE hj p.2)
  · exact (dist_pi_le_iff dist_nonneg).mpr fun p =>
      dist_le_pi_dist z.2.2.2 z'.2.2.2 (Fin.castLE hj p.1, Fin.castLE hj p.2)

theorem Form.mono (h : Form G C J W) (hc : C ≤ C') (hj : J ≤ J') : Form G C' J' W := by
  obtain ⟨F, H, hF, hH, hLip, hW⟩ := h
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hH (Classical.choice inferInstance, 0))
  let F' : Fin J' → D d := fun j => if h : j.val < J then F ⟨j.val,h⟩ else 1
  have he (j : Fin J) : F' (Fin.castLE hj j) = F j := by
    simp [F', j.isLt]
  refine ⟨F', fun z => H (z.1, pick_restrict hj z.2), ?_, fun z => (hH _).trans hc, ?_, ?_⟩
  · intro j
    dsimp only [F']
    split
    · exact ⟨(hF _).1.mono hc hc, (hF _).2.mono hc hc⟩
    · exact pick_ctrl_one (h0.trans hc)
  · intro z z'
    exact (hLip _ _).trans (mul_le_mul hc (max_le_max le_rfl (pick_restrict_dist hj z.2 z'.2))
      dist_nonneg (h0.trans hc))
  · intro k y q
    rw [hW]
    simp only [pick_restrict, features, oldFeatures, he]

theorem Form.one (G : Grid d n) (J : ℕ) (hC : 1 ≤ C) : Form G C J 1 := by
  have hc := zero_le_one.trans hC
  refine ⟨fun _ => 1, fun _ => 1, fun _ => pick_ctrl_one hc, ?_, ?_, fun _ _ _ => rfl⟩
  · intro z
    rwa [abs_one]
  · intro z z'
    rw [sub_self, abs_zero]
    exact mul_nonneg hc dist_nonneg

theorem Form.unit (G : Grid d n) : Form G 1 0 1 := Form.one G _ le_rfl

theorem Form.bound (h : Form G C J W) (k : ℕ) (x : E d) (q : Freq d) :
    |W k x q| ≤ C := by
  obtain ⟨_, _, _, hb, _, he⟩ := h
  rw [he]
  exact hb _

theorem Form.lip_q (h : Form G C J W) (k : ℕ) (x : E d) (q q' : Freq d) :
    |W k x q - W k x q'| ≤ C * dist q q' := by
  obtain ⟨F, H, _, _, hLip, hW⟩ := h
  rw [hW k x q, hW k x q']
  simpa only [features, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
    hLip (features G F k x q) (features G F k x q')

theorem Form.cont {x : E d} {r β a L : ℝ} (h : Form G C J W)
    (hG : GridData x r β a L G) (k : ℕ) : Continuous (Function.uncurry (W k)) := by
  obtain ⟨F, H, hF, hH, hLip, hW⟩ := h
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hH (Classical.choice inferInstance, 0))
  have hcont : LipschitzWith ⟨C, h0⟩ H := by
    apply LipschitzWith.of_dist_le_mul
    intro z z'
    rw [Real.dist_eq]
    exact hLip z z'
  have reg (i : Fin J) : Continuous (F i : E d → E d) := (hF i).1.regular.continuous
  have dreg (i : Fin J) : Continuous (fderiv ℝ (F i : E d → E d)) :=
    (hF i).1.regular.continuous_fderiv (by simp)
  have hold : Continuous (oldFeatures G F k) := by
    unfold oldFeatures
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
    · exact continuous_pi fun i => hG.total_cont.comp (reg i)
    · exact continuous_pi fun p => (dreg p.1).comp (reg p.2)
    · exact continuous_pi fun p => ContinuousLinearMap.continuous_det.comp
        ((dreg p.1).comp (reg p.2))
    · apply continuous_pi
      intro p
      unfold near
      exact continuous_const.max (continuous_const.sub
        ((continuous_const.mul ((reg p.1).dist (reg p.2))).div_const _))
  have eq : Function.uncurry (W k) =
      H ∘ (fun y : E d × Freq d => (y.2, oldFeatures G F k y.1)) :=
    funext fun y => hW k y.1 y.2
  rw [eq]
  exact hcont.continuous.comp (continuous_snd.prodMk (hold.comp continuous_fst))

end HTPair
