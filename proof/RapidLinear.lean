import RapidGauge
import RapidScale

/-! Linear transport of smooth compactly supported maps. -/
noncomputable section
namespace HaefligerThurston.Rapid
open Filter Metric Set
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)

def relocatePerm (g : Diff E) : Equiv.Perm F :=
  e.symm.toEquiv.trans (g.val.trans e.toEquiv)

lemma relocate_apply (g : Diff E) (q : F) : relocatePerm e g q = e (act g (e.symm q)) := rfl

lemma relocate_smooth (g : Diff E) : ContDiff ℝ ∞ (relocatePerm e g) :=
  e.contDiff.comp ((smooth g).comp e.symm.contDiff)

lemma relocate_inside (g : Diff E) {r s : ℝ} (h : Inside g.val r)
    (l : MapsTo e (closedBall 0 r) (closedBall 0 s)) : Inside (relocatePerm e g) s := by
  intro x hx
  have k : x ∉ closedBall (0:F) s := by simpa [mem_closedBall] using hx
  have b : e.symm x ∉ closedBall (0:E) r :=
    fun q => k (by simpa using l q)
  rw [relocate_apply,(Inside.fixes (u:=g) h) _ b,e.apply_symm_apply]

lemma linear_region (r : ℝ) : MapsTo e (closedBall 0 r) (closedBall 0 (‖e.toContinuousLinearMap‖ * r)) := by
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx ⊢
  exact (e.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

def linearPush (g : Diff E) : Diff F := by
  refine ⟨relocatePerm e g,relocate_smooth e g,relocate_smooth e g⁻¹,?_⟩
  obtain ⟨r,h⟩ := support g
  exact ⟨_,relocate_inside e g h (linear_region e r)⟩

lemma linear_act (g : Diff E) (q : F) : act (linearPush e g) q = e (act g (e.symm q)) := rfl

lemma linear_cancel (g : Diff E) : linearPush e.symm (linearPush e g) = g := by
  apply Subtype.ext
  apply Equiv.ext
  intro p
  change e.symm (e (act g (e.symm (e p)))) = act g p
  rw [e.symm_apply_apply,e.symm_apply_apply]

def linearChange : Diff E ≃* Diff F where
  toFun := linearPush e
  invFun := linearPush e.symm
  left_inv := linear_cancel e
  right_inv := linear_cancel e.symm
  map_mul' g h := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change e (act g (act h (e.symm x))) = e (act g (e.symm (e (act h (e.symm x)))))
    rw [e.symm_apply_apply]

lemma linear_inside (g : Diff E) {r s : ℝ} (h : Inside g.val r)
    (l : MapsTo e (closedBall 0 r) (closedBall 0 s)) : Inside (linearChange e g).val s :=
  relocate_inside e g h l

lemma linear_move (g : Diff E) :
    move (linearChange e g) =
        e.toContinuousLinearMap ∘ (move g ∘ e.symm.toContinuousLinearMap) := by
  funext x
  change e (act g (e.symm x)) - x = e (act g (e.symm x) - e.symm x)
  rw [map_sub,e.apply_symm_apply]

def linearCost (n : ℕ) := ‖e.toContinuousLinearMap‖ * (‖e.symm.toContinuousLinearMap‖+1)^n
lemma linearCost_nn (n : ℕ) : 0 ≤ linearCost e n := by unfold linearCost;positivity

theorem linear_gauge [ProperSpace E] [ProperSpace F] (g : Diff E) (n : ℕ) :
    gauge (linearChange e g) n ≤ linearCost e n * gauge g n := by
  apply gauge_le
  intro x i hi
  rw [linear_move]
  let a := e.toContinuousLinearMap
  let b := e.symm.toContinuousLinearMap
  apply (a.norm_iteratedFDeriv_comp_left
    ((smooth_move g).comp b.contDiff).contDiffAt (n:=i) (by simp)).trans
  rw [b.iteratedFDeriv_comp_right (smooth_move g) x (by simp)]
  apply (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _)).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, linearCost,
    mul_right_comm ‖e.toContinuousLinearMap‖ _ (gauge g n),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact mul_le_mul (gauge_size g _ _ _ hi)
    ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (norm_nonneg _)) hi)) (by positivity) (gauge_nn _ _)

end HaefligerThurston.Rapid
