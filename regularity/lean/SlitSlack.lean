import SlitAmbient

/-!
# Moving passive support conditions through bounded linear coordinates

Any fixed multiple of the original slack is permitted by breaking
a segment into finitely many steps. This is enough for linear charts
with a fixed upper norm bound.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter Set Metric Real
open ThinArray.Internal (moderate_smaller)
open scoped ContDiff

variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : Weight I} {w : Witness a} {A : Profile I E}

lemma step_segment {x y : E} {n : ℕ} {r : ℝ}
    (h : dist y x ≤ (n+1:ℝ)*r) :
    ∃ z : E, dist z x ≤ r ∧ dist y z ≤ n*r := by
  let t := (n+1:ℝ)⁻¹
  have hp : 0 < (n+1:ℝ) := by positivity
  have ht : 0 < t := inv_pos.mpr hp
  have ht' : t ≤ 1 := (inv_le_one₀ hp).mpr (by simp)
  refine ⟨x + t • (y-x),?_,?_⟩
  · rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left h ht.le).trans_eq (inv_mul_cancel_left₀ hp.ne' _)
  rw [dist_eq_norm,← sub_sub,show y-x-t • (y-x) = (1-t) • (y-x) by
      rw [sub_smul,one_smul],norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht'),← dist_eq_norm]
  apply (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht')).trans
  rw [← mul_assoc,sub_mul,one_mul,show t*(n+1)=1 from inv_mul_cancel₀ hp.ne',add_sub_cancel_right]

theorem Profile.Admissible.repeated (h : A.Admissible) (a : Weight I) (w : Witness a)
    (n : ℕ) (R : ℝ) (hr : 0 ≤ R) : ∃ S : ℝ, 0 ≤ S ∧
    ∀ᶠ i in cofinite, ∀ x ∈ A.allows i (w.val i) R, ∀ y : E,
      dist y x ≤ n * exp (-w.val i) → y ∈ A.allows i (w.val i) S := by
  induction n generalizing R with
  | zero =>
    refine ⟨R,hr,Eventually.of_forall fun _ x hx y e => ?_⟩
    rw [Nat.cast_zero,zero_mul] at e
    exact (dist_eq_zero.mp (le_antisymm e dist_nonneg)).symm ▸ hx
  | succ n ih =>
    obtain ⟨S,hs,hS⟩ := h.slack a w R hr
    obtain ⟨T,ht,hT⟩ := ih _ hs
    refine ⟨T,ht,?_⟩
    filter_upwards [hS,hT] with i hi hj
    intro x hx y hy
    rw [Nat.cast_succ] at hy
    obtain ⟨z,hz,hz'⟩ := step_segment hy
    exact hj z (hi x hx z hz) y hz'

theorem Profile.Admissible.buffer (h : A.Admissible) (a : Weight I) (w : Witness a)
    (c R : ℝ) (hr : 0 ≤ R) : ∃ S : ℝ, 0 ≤ S ∧
    ∀ᶠ i in cofinite, ∀ x ∈ A.allows i (w.val i) R, ∀ y : E,
      dist y x ≤ c * exp (-w.val i) → y ∈ A.allows i (w.val i) S := by
  obtain ⟨n,hn⟩ := exists_nat_ge c
  obtain ⟨S,hs,hS⟩ := h.repeated a w n R hr
  exact ⟨S,hs,hS.mono fun _ hi x hx y hy => hi x hx y
    (hy.trans (mul_le_mul_of_nonneg_right hn (exp_pos _).le))⟩

lemma cost_pre {u : I → E → ℝ} (h : CostField w u) (B : Test I F E) :
    CostField w (fun i => u i ∘ B.L i) := by
  have hb : Moderate w.val (fun i => ‖B.L i‖) :=
    moderate_smaller (Moderate.const _ B.positive.le) (fun _ => norm_nonneg _) B.norm
  refine ⟨fun i => (h.smooth i).comp (B.L i).contDiff,?_⟩
  intro n
  obtain ⟨c,hc,he⟩ := h.norm n
  refine ⟨_,hc.mul ((hb.add_one w.nonneg).pow n),?_⟩
  intro i x k hk
  rw [(B.L i).iteratedFDeriv_comp_right (h.smooth _) x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (he i _ k hk)
    ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (norm_nonneg _)) hk))
    (by positivity) (hc.1 i)

def Profile.pull (A : Profile I E) (B : Test I F E) : Profile I F where
  allows i t R := (B.L i) ⁻¹' A.allows i t R
  grow := fun {_ _ _ _ _} e hr hs => preimage_mono (A.grow e hr hs)
  radial := by
    intro i t R u hu hv z hz
    rw [mem_preimage,map_smul]
    exact A.radial hu hv _ hz
  central a w R hr := by
    obtain ⟨S,hs,hS⟩ := A.central a w _ (mul_nonneg B.positive.le hr)
    refine ⟨S,hs,?_⟩
    filter_upwards [hS] with i hi
    intro x hx
    apply hi
    rw [mem_closedBall_zero_iff,mul_left_comm]
    exact (B.value _ _).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hx) B.positive.le)

theorem Profile.Admissible.pull (h : A.Admissible) (B : Test I F E) :
    (A.pull B).Admissible where
  slack a w R hr := by
    obtain ⟨S,hs,hS⟩ := h.buffer a w B.bound R hr
    refine ⟨S,hs,?_⟩
    filter_upwards [hS] with i hi
    intro x hx y hy
    apply hi _ hx
    rw [dist_eq_norm,← map_sub]
    exact (B.value i _).trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) B.positive.le)
  cutoff a w R hr := by
    obtain ⟨S,c,hs,hc,hS⟩ := h.cutoff a w R hr
    exact ⟨S,_,hs,cost_pre hc B,hS.mono fun _ hi =>
      ⟨fun _ hx => hi.1 _ hx,fun _ hx => hi.2 _ hx⟩⟩

end HaefligerThurston.ThinArray.Slit
