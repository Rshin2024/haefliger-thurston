import FourierEdgeFragments
/-!
# One uniform chart size pays for the full outer support of the commutator estimate
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

open Metric
variable {R : ℝ}

structure Fits (ε ρ R : ℝ) : Prop where
  pos : 0<ρ
  small : ρ≤1/8
  outer : ρ*|R|<1/8
  slack : ρ + ρ*|R|≤ε

lemma choose_radius (R : ℝ) (he : 0<ε) : ∃ ρ, Fits ε ρ R := by
  let r := min (1/16) ε / (1+|R|)
  have h : 0<r := by unfold r;positivity
  have hr : r+r*|R| = min (1/16) ε := by
    calc
      _ = r*(1+|R|) := by ring
      _ = _ := div_mul_cancel₀ _ (by positivity)
  have e := hr.le.trans (min_le_left ..)
  have a := mul_nonneg h.le (abs_nonneg R)
  exact ⟨r,h,by linarith,by linarith,hr.le.trans (min_le_right ..)⟩

def dilation (ι : Type) [Fintype ι] (hρ : 0<ρ) : Space ι ≃L[ℝ] Space ι :=
  (LinearEquiv.smulOfUnit (Units.mk0 ρ hρ.ne') : Space ι ≃ₗ[ℝ] Space ι).toContinuousLinearEquiv

lemma norm_dilation (hρ : 0<ρ) (x : Space ι) :
    ‖dilation ι hρ x‖=ρ*‖x‖ := by
  change ‖ρ • x‖=_
  rw [norm_smul,norm_of_nonneg hρ.le]

lemma normalize_ball (ι : Type) [Fintype ι] (hρ : 0<ρ) :
    Set.MapsTo (dilation ι hρ).symm (closedBall 0 ρ) (closedBall 0 (↑(1:ℕ))) := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx ⊢
  apply le_of_mul_le_mul_left _ hρ
  rw [←norm_dilation hρ,ContinuousLinearEquiv.apply_symm_apply,Nat.cast_one,mul_one]
  exact hx

variable {f : Rapid.Diff (Space ι)}

lemma shrink_ball (hρ : 0<ρ) (hf : Rapid.Inside f.val R) :
    Rapid.Inside (Rapid.linearChange (dilation ι hρ) f).val (ρ*|R|) := by
  apply Rapid.linear_inside _ _ (hf.enlarge (le_abs_self R))
  intro x hx
  rw [mem_closedBall_zero_iff,norm_dilation]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hρ.le

lemma as_piece (hf : Rapid.Inside f.val R) (e : R<1/8) : f∈localGroup ι := by
  intro x hx
  exact hf x (e.trans_le (le_of_not_gt (fun v => hx (mem_ball_zero_iff.mpr v))))

lemma Local.avoids {a : Block ι} (u : Local ρ d A E a) (x : Space ι)
    (e : Fits ε ρ R) (m : Margin ε E V) (hx : ‖x‖≤ρ*|R|) :
    project (a.1+x)∉V := by
  obtain ⟨y,hy,g⟩ := u.active
  intro h
  apply g
  apply m h
  rw [add_sub_add_left_eq_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hy.le hx).trans e.slack)

lemma Local.factors {a : Block ι} (u : Local ρ d A E a)
    (e : Fits ε ρ R) (m : Margin ε E V) {b : Pieces ι}
    (hb : Rapid.Inside b.val.val (ρ*|R|)) : Fixed V (insert a.1 b) := by
  intro x hx
  by_contra h
  obtain ⟨y,t,q⟩ := insert_local _ _ h
  exact u.avoids y e m (le_of_not_gt fun g => t (hb _ g)) (q ▸ hx)


end HaefligerThurston.Fourier.Edge
