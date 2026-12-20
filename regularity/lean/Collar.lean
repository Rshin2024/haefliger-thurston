import CollarRadial
import SumRules
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A fixed radial collar for a bounded list of factors

For any C ≥ 2, the family is supported in the ball of radius C+1,
fixes the closed unit ball pointwise and sends the closed C-ball into
the open ball of radius 1+β. The forward and inverse displacement
gauges grow at most polynomially in β⁻¹, separately at every order.
-/

noncomputable section
namespace HaefligerThurston.Collar
open Rapid Summation Metric Set
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} {g : Diff E}

lemma outer_image (hC : 2 ≤ C) (b : Param) {x : E} (hx : 1 < ‖x‖) :
    1 < ‖act (squeeze E hC b) x‖ := by
  change 1 < ‖radial (profile C b) x‖
  rw [norm_radial (fun _ => inner C b) (strict hC b)]
  exact (inner C b le_rfl).symm.trans_lt (strict hC b hx)

lemma commutes (hC : 2 ≤ C) (b : Param) (hg : Inside g.val 1) :
    Commute (squeeze E hC b) g := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases h : ‖x‖ ≤ 1
  · have a := (Inside.fixes (u:=g) hg).mapsTo (mem_closedBall_zero_iff.mpr h)
    exact (fixes hC b (mem_closedBall_zero_iff.mp a)).trans
      (congrArg (fun y => g.val y) (fixes hC b h)).symm
  · have h' := lt_of_not_ge h
    rw [hg x h']
    exact (hg _ (outer_image hC b h')).symm

lemma conj_fixed (hC : 2 ≤ C) (b : Param) (hg : Inside g.val 1) :
    squeeze E hC b * g * (squeeze E hC b)⁻¹ = g := by
  rw [(commutes hC b hg).eq,mul_inv_cancel_right]

lemma conj_support (hC : 2 ≤ C) (b : Param) (hg : Inside g.val C) :
    Inside (squeeze E hC b * g * (squeeze E hC b)⁻¹).val (1+b.val) := by
  intro x hx
  let k := squeeze E hC b
  have e : C < ‖act k⁻¹ x‖ := by
    by_contra! he
    have u := image hC b he
    change ‖k • (k⁻¹ • x)‖ < _ at u
    rw [smul_inv_smul] at u
    exact (lt_asymm hx u)
  change k • (g • (k⁻¹ • x)) = x
  rw [show g • (k⁻¹ • x) = (k⁻¹ • x) from hg _ e,smul_inv_smul]

/-- The same chart conjugates every factor. No fragmentation, product
correction, or change in the number of pairs is used. -/
theorem compress_word (hC : 2 ≤ C) (b : Param) (w : Word (Diff E))
    (hg : Inside g.val 1) (hw : val w = g)
    (pairs : ∀ p ∈ w, Inside p.1.val C ∧ Inside p.2.val C) :
    let u := conjugate (squeeze E hC b) w
    u.length = w.length ∧ val u = g ∧
      ∀ p ∈ u, Inside p.1.val (1+b.val) ∧ Inside p.2.val (1+b.val) := by
  dsimp only
  refine ⟨List.length_map _,?_,?_⟩
  · rw [val_conjugate,hw,conj_fixed hC b hg]
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨conj_support hC b (pairs q hq).1,conj_support hC b (pairs q hq).2⟩

omit [InnerProductSpace ℝ E] in
lemma radius_maps (hC : 2 ≤ C) : MapsTo radius (closedBall (0:E) (C+1)) (segment C) := by
  intro x hx
  refine ⟨(radius_pos x).le,?_⟩
  rcases le_total ‖x‖ 1 with h|h
  · exact (radius_inside h).trans (by linarith)
  · rw [radius_outside h]
    exact mem_closedBall_zero_iff.mp hx

variable [ProperSpace E]

lemma radial_bounds (hC : 2 ≤ C) {n : ℕ} {f : Param → ℝ → ℝ}
    (hf : Jets (segment C) n f) :
    Jets (closedBall (0:E) (C+1)) n (fun b x => radial (f b) x - x) := by
  have h := isCompact_closedBall (0:E) (C+1)
  exact ((hf.comp (Jets.fixed _ h radius_smooth n) (fun _ => radius_maps hC)).smul
    (Jets.fixed _ h direction_smooth n)).sub (Jets.fixed _ h contDiff_id n)

omit [ProperSpace E] in
lemma extend_bounds {n : ℕ} {k : Param → Diff E} {R : ℝ}
    (h : Jets (closedBall (0:E) R) n (fun b => move (k b)))
    (inside : ∀ b, Inside (k b).val R) :
    ∃ p : Budget, ∀ b, gauge (k b) n ≤ p.val b := by
  obtain ⟨p,hp⟩ := h.cost
  refine ⟨p,fun b => gauge_le ?_⟩
  intro x
  by_cases hx : x ∈ closedBall (0:E) R
  · exact hp b x hx
  · exact (Fixes.off (n:=n) isClosed_closedBall (Inside.fixes (u:=k b) (inside b)) hx).mono
      le_rfl (p.nn b)

theorem bounds (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (hC : 2 ≤ C) (n : ℕ) :
    ∃ p : Budget, ∀ b, gauge (squeeze E hC b) n ≤ p.val b ∧
      gauge (squeeze E hC b)⁻¹ n ≤ p.val b := by
  obtain ⟨p,hp⟩ := extend_bounds (k:=squeeze E hC)
    (radial_bounds hC (profile_bounds hC n)) (support hC)
  obtain ⟨q,hq⟩ := extend_bounds (k:=fun b => (squeeze E hC b)⁻¹)
    (radial_bounds hC (back_bounds hC n)) (fun b => (support hC b).inv)
  refine ⟨p.sum q,fun b => ⟨?_,?_⟩⟩
  · exact (hp b).trans ((le_add_of_nonneg_right (q.nn b)).trans (p.sum_le q b))
  · exact (hq b).trans ((le_add_of_nonneg_left (p.nn b)).trans (p.sum_le q b))

/-- Both finite-order gauges use a common exponent and constant.
The family itself is independent of the derivative order. -/
theorem polynomial (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (hC : 2 ≤ C) (n : ℕ) :
    ∃ K : ℝ, ∃ d : ℕ, 1 ≤ K ∧ ∀ b : Param,
      gauge (squeeze E hC b) n ≤ K * b.val⁻¹^d ∧
      gauge (squeeze E hC b)⁻¹ n ≤ K * b.val⁻¹^d := by
  obtain ⟨p,hp⟩ := bounds E hC n
  exact ⟨p.c,p.k,p.large,hp⟩

theorem euclidean (I : Type) [Fintype I] (hC : 2 ≤ C) :
    ∃ k : Param → Diff (EuclideanSpace ℝ I),
      (∀ b, Inside (k b).val (C+1) ∧
        (∀ x, ‖x‖ ≤ 1 → act (k b) x = x) ∧ (∀ x, ‖x‖ ≤ C → ‖act (k b) x‖ < 1+b.val)) ∧
      ∀ n : ℕ, ∃ K : ℝ, ∃ d : ℕ, 1 ≤ K ∧ ∀ b : Param,
        gauge (k b) n ≤ K * b.val⁻¹^d ∧ gauge (k b)⁻¹ n ≤ K * b.val⁻¹^d :=
  ⟨squeeze _ hC,fun b => ⟨support hC b,fun _ => fixes hC b,fun _ => image hC b⟩,
    polynomial _ hC⟩

end HaefligerThurston.Collar
