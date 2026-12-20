import FiniteCritical.WordTravel
import FiniteCritical.ControlBounds
import FiniteCritical.FactorLocal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# A smooth displacer and controlled roots on a ball

A cutoff translation divided by m gives a small diffeomorphism for all
sufficiently large m. The inverse of its m-th power displaces the original
ball. This construction also supplies an arbitrarily fine time splitting
without assuming that a general diffeomorphism admits roots.
-/

noncomputable section
namespace Critical.Word

open Equiv Metric Set
open Critical.Shift
open scoped ContDiff NNReal
open FiniteOrderTools.Rapid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {v : E} {m r : ℕ} {t : Perm E}

theorem actor_pow (h : Actor R t) (m : ℕ) : Actor R (t^m) := by
  induction m with
  | zero => rw [pow_zero]; exact Actor.one _
  | succ m ih =>
    rw [pow_succ']
    exact ⟨h.supp.mul ih.supp,h.regular.comp ih.regular,ih.back.comp h.back⟩

private theorem bounded_jets {f : E → E} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ Size f r M := by
  choose b hb using fun k : Fin (r+1) =>
    (hc.iteratedFDeriv (𝕜:=ℝ) k.val).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv (by simp))
  obtain ⟨M,hM⟩ := (Set.finite_range b).exists_le
  refine ⟨M,(norm_nonneg _).trans ((hb 0 0).trans (hM _ ⟨0,rfl⟩)),?_⟩
  intro z k h
  let i : Fin (r+1) := ⟨k,by omega⟩
  exact (hb i z).trans (hM _ ⟨i,rfl⟩)

private theorem divided_jets {f : E → E} (hf : ContDiff ℝ ∞ f)
    {M : ℝ} (h : Size f r M) (m : ℕ) : Size ((m:ℝ)⁻¹ • f) r (M/m) := by
  intro x k hk
  have hfk : ContDiff ℝ k f := hf.of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply hfk.contDiffAt,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (m:ℝ)⁻¹),div_eq_mul_inv,mul_comm M]
  exact mul_le_mul_of_nonneg_left (h x k hk) (by positivity)

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- The uniform construction for §10. The corridor and all constants
are chosen before m. Both the step and its inverse have size at most K/m. -/
theorem travel_family (r : ℕ) (hR : 0 ≤ R) (hv : 2*R < ‖v‖) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m : ℕ, K ≤ m → ∃ t : Perm E,
      Travel R v m t ∧ Actor (R+‖v‖+1) t ∧
      Small r (R+‖v‖+1) (K/m) t ∧ Small r (R+‖v‖+1) (K/m) t⁻¹ := by
  let φ : ContDiffBump (0:E) := ⟨R+‖v‖,R+‖v‖+1,by linarith,by linarith⟩
  let u : E → E := fun x => φ x • v
  have hu : ContDiff ℝ ∞ u := φ.contDiff.smul contDiff_const
  have hc : HasCompactSupport u :=
    HasCompactSupport.smul_right (f' := fun _ => v) φ.hasCompactSupport
  obtain ⟨M,hM,hb⟩ := bounded_jets hu hc (r+1)
  let K := 2*Calculus.cost r*M+1
  have hcost := Calculus.cost_ge r
  have hcost' := Calculus.cost_nonneg r
  have hk : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨K,hk,?_⟩
  intro m hm
  have hm' : (0:ℝ) < m := zero_lt_one.trans_le (hk.trans hm)
  have hM' : M < K := by
    have : M ≤ 2*Calculus.cost r*M :=
      le_mul_of_one_le_left hM (by linarith)
    exact this.trans_lt (lt_add_one _)
  have he : M / m < 1 := (div_lt_one hm').mpr (hM'.trans_le hm)
  have hd := divided_jets hu hb m
  let D : ℝ≥0 := ⟨M / m, by positivity⟩
  have hD : D < 1 := he
  have ha (x : E) : ‖fderiv ℝ ((m:ℝ)⁻¹ • u) x‖₊ ≤ D := by
    change ‖fderiv ℝ ((m:ℝ)⁻¹ • u) x‖ ≤ M / m
    rw [← norm_iteratedFDeriv_one]
    exact hd x 1 (by omega)
  obtain ⟨e,heq,hf,hg⟩ := FiniteOrderTools.Factor.perturbation
    (u:=(m:ℝ)⁻¹ • u) (contDiff_const.smul hu) hD ha
  let p : Perm E := e.toEquiv
  have hout : Supported (closedBall (0:E) (R+‖v‖+1)) p := by
    intro x hx
    have hz : φ x = 0 := φ.zero_of_le_dist (le_of_not_ge (mt mem_closedBall.mpr hx))
    change e x = _
    simp [heq,u,hz]
  have hp : Actor (R+‖v‖+1) p := ⟨hout,hf,hg⟩
  have hs : Small r (R+‖v‖+1) (M/m) p := by
    have he' : (p : E → E) - id = (m:ℝ)⁻¹ • u := by
      funext x
      change e x - x = _
      rw [heq,add_sub_cancel_left]
    refine ⟨hout,hf.of_le (by simp),hg.of_le (by simp),?_⟩
    rw [he']
    exact Calculus.size_mono hd (Nat.le_succ _) le_rfl
  have he₂ : 2*Calculus.cost r*(M/m) ≤ K/m := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm'.le
  have he₃ : K / m ≤ 1 := (div_le_one hm').mpr hm
  refine ⟨p⁻¹,⟨by exact_mod_cast hm',hv,?_⟩,hp.inv,
    (hs.inv (he₂.trans he₃)).mono le_rfl he₂,?_⟩
  · intro x hx
    rw [inv_inv]
    have hx' : φ x = 1 := φ.one_of_mem_closedBall hx
    change e x = _
    simp [heq,u,hx']
  · rw [inv_inv]
    exact hs.mono le_rfl (div_le_div_of_nonneg_right hM'.le hm'.le)

/-- The explicit outer support radius is 3R+2. -/
theorem exists_disjoint_actor (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (R : ℝ) (hR : 0 ≤ R) :
    ∃ T : Perm E, Actor (3*R+2) T ∧
      Disjoint (T '' closedBall (0:E) R) (closedBall (0:E) R) := by
  obtain ⟨v,hv⟩ := exists_norm_eq E (show 0 ≤ 2*R+1 by positivity)
  obtain ⟨K,_,h⟩ := travel_family 1 hR (show 2*R < ‖v‖ by linarith)
  obtain ⟨m,hm⟩ := exists_nat_gt K
  obtain ⟨t,ht,hsm,_,_⟩ := h m hm.le
  exact ⟨t^m,(actor_pow hsm m).mono (by linarith),ht.disjoint⟩

/-- A single compactly supported smooth actor for every pair in a ball. -/
theorem exists_displacer (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (R : ℝ) (hR : 0 ≤ R) :
    ∃ T : Perm E, Actor (3*R+2) T ∧
      ∀ x y : Perm E, Supported (closedBall (0:E) R) x →
        Supported (closedBall (0:E) R) y → Commute (T*x⁻¹*T⁻¹) y := by
  obtain ⟨T,hT,d⟩ := exists_disjoint_actor E R hR
  exact ⟨T,hT,fun _ _ hx hy => displacer_commute d hx hy⟩

end Critical.Word
