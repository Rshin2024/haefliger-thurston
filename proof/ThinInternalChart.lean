import ThinInternalEndpoints

/-!
# Charts of the whole Euclidean space

Charts need not have compact support. In a conjugation only positive
derivatives on the original support ball and its image are charged.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Filter Metric Set Real Topology
open scoped ContDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B d : I → ℝ}

lemma moderate_raise (h : Moderate A d) (hb : ∀ i, 0 ≤ B i)
    (he : ∀ᶠ i in cofinite, A i ≤ B i) : Moderate B d := by
  obtain ⟨p,c,k,hc,hk,hd⟩ := h
  obtain ⟨r,hr⟩ := ((eventually_cofinite.mp he).image d).exists_le
  refine ⟨p,max c r,k,hc.trans (le_max_left ..),hk,?_⟩
  intro i
  by_cases q : A i ≤ B i
  · exact (hd i).trans (mul_le_mul (le_max_left ..)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left q hk)) (exp_pos _).le
      (hc.trans (le_max_left ..)))
  · exact ((hr _ ⟨i,q,rfl⟩).trans (le_max_right ..)).trans
      (le_mul_of_one_le_right (hc.trans (le_max_left ..))
        (one_le_exp_iff.mpr (mul_nonneg hk (hb i))))

structure Spatial (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  perm : Equiv.Perm E
  smooth : ContDiff ℝ ∞ perm
  inverse : ContDiff ℝ ∞ perm.symm

namespace Spatial

variable (F : Spatial E) {D : Set E} {u : Diff E}

def rev : Spatial E := ⟨F.perm.symm,F.inverse,F.smooth⟩

lemma image_fixes (h : Fixes D u) {p : E} (hp : F.perm.symm p ∉ D) :
    (F.perm * u.val * F.perm⁻¹) p = p := by
  change F.perm (act u (F.perm.symm p)) = p
  rw [h _ hp,F.perm.apply_symm_apply]

variable [ProperSpace E]

def action : Diff E →* Diff E where
  toFun g := by
    refine ⟨F.perm * g.val * F.perm⁻¹,F.smooth.comp ((Rapid.smooth g).comp F.inverse),?_,?_⟩
    · rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
      exact F.smooth.comp ((Rapid.smooth g⁻¹).comp F.inverse)
    obtain ⟨r,hr⟩ := support g
    obtain ⟨s,hs⟩ := ((isCompact_closedBall (0:E) r).image F.smooth.continuous).isBounded.subset_closedBall 0
    refine ⟨s,fun p hp => F.image_fixes (Inside.fixes hr) ?_⟩
    intro h
    exact hp.not_ge (mem_closedBall_zero_iff.mp (hs ⟨_,h,F.perm.apply_symm_apply _⟩))
  map_one' := by
    apply Subtype.ext
    change F.perm * 1 * F.perm⁻¹ = 1
    group
  map_mul' g h := by
    apply Subtype.ext
    change F.perm * (g.val*h.val) * F.perm⁻¹ =
      F.perm * g.val * F.perm⁻¹ * (F.perm * h.val * F.perm⁻¹)
    group

lemma acts (u : Diff E) (p : E) :
    act (F.action u) p = F.perm (act u (F.perm.symm p)) := rfl

lemma fixes {U : Set E} (h : Fixes D u) (k : MapsTo F.perm D U) : Fixes U (F.action u) := by
  intro z hz
  exact F.image_fixes h (fun e => hz ((F.perm.apply_symm_apply z) ▸ k e))

lemma conjugate_move (u : Diff E) :
    move (F.action u) = Rapid.drift F.perm u ∘ F.perm.symm := by
  funext z
  change F.perm (act u (F.perm.symm z)) - z =
      F.perm (act u (F.perm.symm z)) - F.perm (F.perm.symm z)
  rw [F.perm.apply_symm_apply]

theorem estimate {n : ℕ} {a b ε : ℝ} (hu : Size (move u) n ε)
    (hd : IsClosed D) (hc : Convex ℝ D) (hs : Fixes D u)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ y ∈ D, At (fderiv ℝ F.perm) n y a)
    (l : ∀ y ∈ D, At (fderiv ℝ F.perm.symm) n (F.perm y) b) :
    Size (move (F.action u)) n (loss n a b ε) := by
  have he := (hu 0).nonneg
  have hk := cost_nonneg n
  intro p
  by_cases hp : F.perm.symm p ∈ D
  · have hy := hs.mapsTo hp
    have ha' := drift_bound F.smooth hc hp hy h (hu _)
    have hl := l _ hp
    rw [F.perm.apply_symm_apply] at hl
    have hD (i : ℕ) (hi : 1 ≤ i) (e : i ≤ n) :
        ‖iteratedFDeriv ℝ i F.perm.symm p‖ ≤ (b+1)^i := by
      apply le_trans _ (le_self_pow₀ (le_add_of_nonneg_left hb) (by omega : i ≠ 0))
      cases i with
      | zero => omega
      | succ i =>
        rw [← norm_iteratedFDeriv_fderiv]
        exact (hl _ (by omega)).trans (le_add_of_nonneg_right zero_le_one)
    rw [conjugate_move]
    intro i hi
    apply (norm_iteratedFDeriv_comp_le (n:=i) (smooth_drift F.smooth u) F.inverse
      (by simp) p (ha'.mono hi le_rfl) (fun j hj e => hD j hj (e.trans hi))).trans
    have hf : (i.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
    exact mul_le_mul (mul_le_mul_of_nonneg_right hf ha'.nonneg)
      (pow_le_pow_right₀ (le_add_of_nonneg_left hb) hi) (by positivity) (by positivity)
  · have hv : move (F.action u) =ᶠ[𝓝 p] 0 := by
      filter_upwards [(F.inverse.continuous.continuousAt (x:=p))
        (hd.isOpen_compl.mem_nhds hp)] with y hy
      exact sub_eq_zero.mpr (F.image_fixes hs hy)
    exact (vanished hv n).mono le_rfl (by unfold loss; positivity)

end Spatial
end HaefligerThurston.ThinArray.Internal
