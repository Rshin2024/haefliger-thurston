import FourierTowerPlots
import FourierTransfer
/-!
# The two actual spatial tails through an arbitrary fixed order

A torus gauge bounds the Fourier energy on the unit tile. The sharp
cube projection has exactly the requested nominal bandwidth. Both
ordinary and nonstationary estimates use Euclidean Fréchet norms.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Cut
open MeasureTheory Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Torus.Field ι}
  {r u d : ℕ} {L T A B M : ℝ}

def sharp (ι : Type) [Fintype ι] [DecidableEq ι] (hl : 0≤L) : Cutoff ι L where
  χ k := if k ∈ box ι L then 1 else 0
  core _ hk := ite_eq_left (mem_box hk)
  outer _ hk := ite_eq_right (fun h => hk ((box_iff (by positivity)).mpr
    (((box_iff hl).mp h).trans (by linarith))))
  bound _ := by split <;> simp

lemma col_sharp (hl : 0≤L) (F : Torus.Field ι) (i : ι) :
    col (select L F) i = (sharp ι hl).truncate (col F i) := by
  rw [select,col_synth (modes_real F)]
  funext x
  have hs : box ι L ⊆ box ι (2*L) := fun _ h => (box_iff (by positivity)).mpr
    (((box_iff hl).mp h).trans (by linarith))
  unfold Cutoff.truncate
  apply Eq.trans _ (Finset.sum_subset hs (fun k _ hk => ?_))
  · apply Finset.sum_congr rfl;intro k hk
    change modes F i k * char (freq k) x = ((if k ∈ box ι L then 1 else 0) *
      modes F i k) * char (freq k) x
    rw [ite_eq_left hk,one_mul]
  · rw [show (sharp ι hl).χ k = 0 from ite_eq_right hk,zero_mul,zero_mul]

lemma energy (hf : Regular F) (h : Rapid.Size F r M) (i : ι) :
    Real.sqrt (squareAt r (col F i)) ≤ M := by
  have he : ‖cproj i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x;rw [cproj_norm,one_mul];exact PiLp.norm_apply_le x i
  have e (x : Space ι) : ‖iteratedFDeriv ℝ r (col F i) x‖ ≤ M :=
    ((cproj i).norm_iteratedFDeriv_comp_left hf.smooth.contDiffAt (by simp)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) he).trans (h x r le_rfl))
  apply Real.sqrt_le_iff.mpr;refine ⟨h.nonneg,?_⟩
  have hc : Integrable (fun _ => M^2) (volume.restrict (Blend.cell ι)) :=
    Blend.integrable continuous_const
  unfold squareAt
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hc
    (Filter.Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (e x) 2)).trans
  rw [setIntegral_const,Blend.volume_one,one_smul]

lemma vector (hf : Regular F) (hM : 0≤M)
    (h : ∀ i x k, k≤u → ‖iteratedFDeriv ℝ k (col F i) x‖ ≤ M) :
    Rapid.Size F u (Fintype.card ι*M) := by
  intro x k hk
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [mul_assoc]
  apply Evaluation.vector_norm;intro i
  have he := (cproj i).iteratedFDeriv_comp_left hf.smooth.contDiffAt
    (show (k:WithTop ℕ∞) ≤ ∞ by simp) (x:=x)
  have hh := (iteratedFDeriv ℝ k (cproj i ∘ F) x).le_opNorm v
  rw [he] at hh
  rw [←cproj_norm i]
  apply hh.trans
  rw [←he]
  exact mul_le_mul_of_nonneg_right (h i x k hk) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

omit [DecidableEq ι] in
lemma col_sub (F G : Torus.Field ι) (i : ι) : col (F-G) i = col F i-col G i :=
  funext fun x => map_sub (cproj i) (F x) (G x)

theorem raw (hl : 1≤L) (hr : u+Fintype.card ι < r) (hf : Regular F) (h : Rapid.Size F r M) :
    Rapid.Size (F-select L F) u
      (Fintype.card ι*(M*(2*6^Fintype.card ι * L⁻¹^(r-u-Fintype.card ι)))) := by
  have h0 := zero_le_one.trans hl
  have hm := h.nonneg
  apply vector (Upgrade.sub_regular hf (select_cube h0 _).toRegular) (by positivity)
  intro i x k hk
  rw [col_sub,col_sharp h0]
  have hs : ContDiff ℝ ∞ (col F i) := (cproj i).contDiff.comp hf.smooth
  exact (sharp ι h0).estimate hs.continuous (col_per hf i) hl hr hm
    (fun m e => (coeff_decay hs (col_per hf i) r m
      ((zero_lt_one.trans_le hl).trans e)).trans (energy hf h i)) x k hk

def factor (ι : Type) [Fintype ι] [DecidableEq ι] (d u : ℕ) (A B L T : ℝ) :=
  (Lift.price ι d * 2 * 6^Fintype.card ι) * A^(7*d+Fintype.card ι+1) *
    (euclid ι L)^Fintype.card ι * T⁻¹^(d-u-Fintype.card ι) * (1+B)

theorem transport [Nonempty ι] (Y : Lift (standard ι)) (hl : 1 ≤ L) (ha : 1 ≤ A)
    (hb : 0 ≤ B) (hm : 0 ≤ M) (h₁ : ∀ x, ‖fderiv ℝ Y.h x‖ ≤ A)
    (h₂ : ∀ x, ‖fderiv ℝ Y.h.symm x‖ ≤ A)
    (hd : u+Fintype.card ι < d) (hh : Evaluation.Frechet (d+1) B Y.moved)
    (hf : Cube L F) (hM : Small M F) (hsep : 2*A*euclid ι L ≤ T) :
    Rapid.Size (Torus.forward Y F-select (2*T) (Torus.forward Y F)) u
      (Fintype.card ι * (factor ι d u A B L T * M)) := by
  have h₀ := euclid_one (ι:=ι) hl
  have ht : 0 ≤ T := (by positivity : 0 ≤ 2*A*euclid ι L).trans hsep
  have hc (i : ι) (x) : ‖col F i x‖ ≤ M := by
    rw [col_apply,Complex.norm_real]
    exact (PiLp.norm_apply_le _ _).trans (hM x)
  have hp : 0 ≤ factor ι d u A B L T := by
    have e := Lift.price_nn ι d
    unfold factor;positivity
  apply vector (Upgrade.sub_regular (forward_regular Y hf.toRegular)
    (select_cube (by positivity) _).toRegular) (mul_nonneg hp hm)
  intro i x k hk
  rw [col_sub,col_select ht,col_forward]
  exact Y.transport h₀ ha hb hm h₁ h₂ hd hh hf.trig hc (boxCut ι ht) hsep i x k hk

end HaefligerThurston.Fourier.Tower.Cut
