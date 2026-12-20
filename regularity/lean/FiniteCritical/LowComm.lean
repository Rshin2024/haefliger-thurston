import FiniteCritical.LowFields
import FiniteCritical.WordCore

/-!
Exact displacements of the low-mode commutators.  Affinity of the first map
is used only on the small support ball, which the second map preserves.
-/
noncomputable section
namespace Critical.Low
open FiniteOrderTools.Rapid Metric
open scoped ContDiff commutatorElement

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℕ} {K A τ ε : ℝ} {F L : Diff E}

def core (F L : Diff E) := lie (move F) (move L)

lemma core_smooth (F L : Diff E) : ContDiff ℝ ∞ (core F L) :=
  lie_smooth (smooth_move _) (smooth_move _)

lemma lie_scale {P V : E → E} (hp : ContDiff ℝ ∞ P)
    (hv : ContDiff ℝ ∞ V) (ht : 0 < τ) :
    lie (τ • P) (τ⁻¹ • V) = lie P V := by
  funext x
  rw [lie,lie,fderiv_const_smul (hp.differentiable (by simp) x),
    fderiv_const_smul (hv.differentiable (by simp) x),
    Pi.smul_apply, Pi.smul_apply,smul_apply,smul_apply,map_smul,map_smul,
    smul_inv_smul₀ ht.ne',inv_smul_smul₀ ht.ne']

structure Fixed (r : ℕ) (K τ : ℝ) (F : Diff E) : Prop where
  inside : Inside F.val 1
  bound : Size (move F) (r+2) (K*τ)
  affine : ∀ x y, ‖x‖ ≤ 9/32 → ‖y‖ ≤ 9/32 →
    move F y - move F x = fderiv ℝ (move F) x (y-x)

structure Moving (r : ℕ) (K τ ε : ℝ) (F L : Diff E) : Prop where
  inside : Inside L.val (9/32)
  bound : Size (move L) (r+2) (K*ε/τ)
  lead : Size (core F L) (r+1) (K*ε)

lemma scaled_small (hK : 0 ≤ K) (ht : 0 < τ) (he : ε ≤ τ^2) :
    K*ε/τ ≤ K*τ := by
  rw [div_le_iff₀ ht,mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left he hK

namespace Fields.Control
variable [Fintype J] [CompleteSpace E] [Nontrivial E] {S : Fields J E}

theorem stationary (h : S.Control r A K) (ht : 0 < τ) (hs : K*τ ≤ 1/2) :
    ∃ F : J → Diff E, (∀ j, Fixed r K τ (F j)) ∧ ∀ j, move (F j) = τ • S.P j := by
  have ex (j : J) : ∃ u : Diff E, move u = τ • S.P j ∧ Inside u.val 1 := by
    have u : Holds (τ • S.P j) 1 := fun x hx => by
      rw [Pi.smul_apply,S.P_support j x hx,smul_zero]
    exact plus_exists ((S.P_smooth j).const_smul τ) u (by omega : 1≤r+2)
      (size_scalar (S.P_smooth j) (h.left j) ht.le) ((mul_comm _ _).le.trans hs)
  choose F hf hi using ex
  refine ⟨F,fun j => ⟨hi j, ?_, ?_⟩,hf⟩
  · rw [hf j,mul_comm K]
    exact size_scalar (S.P_smooth j) (h.left j) ht.le
  · intro x y hx hy
    rw [hf j,fderiv_const_smul ((S.P_smooth j).differentiable (by simp) x),
      Pi.smul_apply,Pi.smul_apply,smul_apply,← smul_sub,S.affine j x y hx hy]

theorem dynamics (h : S.Control r A K) (ht : 0 < τ) (hs : K*τ ≤ 1/2)
    {f : J → Diff E} (hf : ∀ j, move (f j) = τ • S.P j)
    {p : E → E} (hp : ContDiff ℝ ∞ p) (hsupp : Holds p (9/32))
    (hε : 0 ≤ ε) (he : ε ≤ τ^2) (sp : Size p (r+2) (A*ε)) :
    ∃ l : J → Diff E, (∀ j, Moving r K τ ε (f j) (l j)) ∧
      ∀ x, ∑ j, core (f j) (l j) x = p x := by
  have sc (j : J) : Size (τ⁻¹ • S.V j p) (r+2) (K*ε/τ) := by
    rw [div_eq_inv_mul]
    exact size_scalar (S.V_smooth hp j) (h.right hp hε sp j) (inv_nonneg.mpr ht.le)
  have ex (j : J) : ∃ u : Diff E, move u = τ⁻¹ • S.V j p ∧ Inside u.val (9/32) := by
    have u : Holds (τ⁻¹ • S.V j p) (9/32) := fun x hx => by
      rw [Pi.smul_apply,S.V_support hsupp j x hx,smul_zero]
    exact plus_exists ((S.V_smooth hp j).const_smul τ⁻¹) u (by omega : 1≤r+2)
      (sc j) ((scaled_small (zero_le_one.trans h.ge) ht he).trans hs)
  choose l hl hi using ex
  have c (j : J) : core (f j) (l j) = S.leading j p := by
    rw [core,hf,hl,lie_scale (S.P_smooth j) (S.V_smooth hp j) ht]
    rfl
  refine ⟨l,fun j => ⟨hi j,hl j ▸ sc j, ?_⟩,?_⟩
  · rw [c]
    exact h.main hp hε sp j
  · intro x
    simp_rw [c]
    exact S.split p hp hsupp x

end Fields.Control

variable (h : Fixed r K τ F) (q : Moving r K τ ε F L)

include h q in
lemma comm_support (hs : K*τ ≤ 1/32) : Inside ⁅F,L⁆.val (3/8) := by
  intro x hx
  have hl : act L⁻¹ x = x := q.inside.inv x (by linarith)
  have hu : 9/32 < ‖act F⁻¹ x‖ := by
    have d : ‖x - act F⁻¹ x‖ ≤ K*τ := by
      have e := (h.bound (act F⁻¹ x)).value
      simpa only [move,act,Pi.sub_apply,id_eq,smul_inv_smul] using e
    linarith [norm_sub_norm_le x (act F⁻¹ x)]
  have he : L • (F⁻¹ • x) = F⁻¹ • x := q.inside _ hu
  change ⁅F,L⁆ • x = x
  change L⁻¹ • x = x at hl
  simp only [commutatorElement_def,mul_smul,hl,he,smul_inv_smul]

include h q in
lemma affine_exact (x : E) : move F (act L x) - move F x =
    fderiv ℝ (move F) x (move L x) := by
  by_cases hx : ‖x‖ ≤ 9/32
  · have hl : ‖act L x‖ ≤ 9/32 :=
      mem_closedBall_zero_iff.mp ((Inside.fixes (u:=L) q.inside).mapsTo
        (mem_closedBall_zero_iff.mpr hx))
    exact h.affine x (act L x) hx hl
  · have he : act L x = x := q.inside x (lt_of_not_ge hx)
    change move F (act L x) - move F x = fderiv ℝ (move F) x (act L x - x)
    rw [he,sub_self,sub_self,map_zero]

include h q in
lemma numerator (x : E) : F • L • x - L • F • x = (core F L - rem (move L) F) x := by
  simp only [Pi.sub_apply,core,lie,rem,drift,Function.comp_apply]
  rw [← affine_exact h q x]
  simp only [move_apply,act]
  abel


/- The identity retains the order of the inverse, and can also take a nonempty suffix. -/
include h q in
lemma contribution (V : Diff E) :
    move (⁅F,L⁆ * V) =
      (core F L - rem (move L) F) ∘ act ((L*F)⁻¹ * V) + move V := by
  funext x
  let y := ((L*F)⁻¹ * V) • x
  have hy : L • F • y = V • x := by
    unfold y
    rw [← mul_smul,mul_smul (L*F)⁻¹,smul_inv_smul]
  have he : (⁅F,L⁆ * V) • x = F • L • y := by
    rw [show ⁅F,L⁆ = F * L * (L*F)⁻¹ by rw [commutatorElement_def,mul_inv_rev,mul_assoc]]
    rw [mul_assoc,mul_smul,mul_smul]
  rw [move_apply,he,Pi.add_apply,Function.comp_apply,move_apply]
  change _ = (core F L - rem (move L) F) y + _
  rw [← numerator h q y,hy,sub_add_sub_cancel]

include h q in
lemma comm_displacement :
    move ⁅F,L⁆ = (core F L - rem (move L) F) ∘ act (L*F)⁻¹ := by
  have z : move (1:Diff E) = 0 := by funext x; simp [move_apply]
  simpa only [mul_one,z,add_zero] using contribution h q (1:Diff E)

include h q in
theorem comm_integral [CompleteSpace E] (x : E) :
    let y := act (L*F)⁻¹ x
    move ⁅F,L⁆ x =
      fderiv ℝ (move F) y (move L y) - fderiv ℝ (move L) y (move F y) -
        ∫ t in (0:ℝ)..1, (1-t) • fderiv ℝ (fderiv ℝ (move L))
          (y+t • move F y) (move F y) (move F y) := by
  rw [comm_displacement h q,Function.comp_apply,Pi.sub_apply,
    rem_integral (smooth_move L)]
  rfl

include h q in
lemma rem_bound [CompleteSpace E] (ht : 0 < τ) (hs : K*τ ≤ 1) :
    Size (rem (move L) F) r (taylorCost r*K^3*(τ*ε)) := by
  have e := rem_size (smooth_move L) (lower (lower q.bound))
    (grow h.bound (by omega : r ≤ r+2) le_rfl) hs
  exact grow e le_rfl (le_of_eq (by field_simp))

end Critical.Low
