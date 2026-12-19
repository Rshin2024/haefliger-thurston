import PrefixPhaseGeometry
/-!
# Fourier coefficients of the pushforward of a single mode

The integral is over a genuine lattice tile. Characters have the
period-one convention. No lift of a real phase is assumed periodic.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Smooth Evaluation
open scoped Topology ContDiff RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Frame ι}
    {k ξ : Space ι}

def Dual (b : Frame ι) (k : Space ι) := ∀ i, ∃ z : ℤ, ⟪k,b i⟫ = z
def char (k x : Space ι) := Complex.exp ((↑(2*Real.pi*⟪k,x⟫) : ℂ) * Complex.I)

omit [DecidableEq ι] in
lemma Dual.lattice (h : Dual b k) (v : Lattice b) : ∃ z : ℤ, ⟪k,v.val⟫ = z := by
  have h' : v.val ∈ Submodule.span ℤ (Set.range b) := v.property

  generalize hv : v.val = y at h' ⊢
  clear hv
  induction h' using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx;exact h i
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    exact ⟨m+n,by rw [inner_add_right,hm,hn,Int.cast_add]⟩
  | smul m x _ hx =>
    obtain ⟨n,hn⟩ := hx
    exact ⟨m*n,by rw [←Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,hn,Int.cast_mul]⟩

omit [DecidableEq ι] in
lemma Dual.per (h : Dual b k) : Periodic b (char k) := by
  intro v x
  obtain ⟨n,hn⟩ := h.lattice v
  rw [char,char,inner_add_right,hn,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  have e : (↑(2*Real.pi*(n:ℝ)) : ℂ) * Complex.I =
      (n:ℂ) * (2 * Real.pi * Complex.I) := by push_cast;ring
  rw [e,Complex.exp_int_mul_two_pi_mul_I,one_mul]

omit [DecidableEq ι] in
lemma Dual.neg (h : Dual b k) : Dual b (-k) := by
  intro i
  obtain ⟨z,hz⟩ := h i
  exact ⟨-z,by rw [inner_neg_left,hz,Int.cast_neg]⟩

namespace Lift
variable (Y : Lift b)

def oscillation (k ξ x : Space ι) := char (-ξ) (Y.h x) * char k x

omit [DecidableEq ι] in
lemma periodic_oscillation (hk : Dual b k) (hξ : Dual b ξ) :
    Periodic b (Y.oscillation k ξ) := by
  intro v x
  rw [oscillation,Y.deck,hξ.neg.per v,hk.per v]
  rfl

def pushed (k : Space ι) (i j : ι) (y : Space ι) :=
  value (Y.h.symm y) (Y.J i j) • char k (Y.h.symm y)

lemma periodic_pushed (hk : Dual b k) (i j : ι) : Periodic b (Y.pushed k i j) := by
  intro v x
  rw [pushed,pushed,Y.inverse_deck,hk.per v]
  exact congrArg (fun c : ℝ => c • char k (Y.h.symm x)) (Y.J_per i j v _)

def coefficient (μ : Measure (Space ι)) (b : Frame ι) (ξ : Space ι) (g : Space ι → ℂ) :=
  ∫ y in tile b, char (-ξ) y * g y ∂μ

theorem pushed_coefficient (μ : Measure (Space ι)) [μ.IsAddHaarMeasure]
    (hk : Dual b k) (hξ : Dual b ξ) (i j : ι) :
    coefficient μ b ξ (Y.pushed k i j) =
      pair μ b (Y.oscillation k ξ) (Y.jacobian * Y.J i j) := by
  have he : Periodic b (fun y => char (-ξ) y * Y.pushed k i j y) :=
    fun v y => congrArg₂ (· * ·) (hξ.neg.per v y) (Y.periodic_pushed hk i j v y)
  rw [coefficient,Y.change μ he,pair]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [pushed,Y.h.symm_apply_apply,map_mul,Y.jacobian_apply,oscillation]
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring

omit [DecidableEq ι] in
lemma scaled_phase (k ξ : Space ι) (hξ : 0 < ‖ξ‖) :
    Y.oscillation k ξ = fun x => Complex.exp
      (Complex.ofRealCLM (value x (Y.phase (‖ξ‖⁻¹ • k) (‖ξ‖⁻¹ • ξ))) *
        ((2*Real.pi*‖ξ‖ : ℝ):ℂ) * Complex.I) := by
  funext x
  rw [oscillation,char,char,←Complex.exp_add,Complex.ofRealCLM_apply]
  change _ = Complex.exp ((↑(⟪‖ξ‖⁻¹ • k,x⟫ - ⟪‖ξ‖⁻¹ • ξ,Y.h x⟫) : ℂ) * _ * _)
  rw [inner_neg_left,real_inner_smul_left,real_inner_smul_left]
  congr 1
  push_cast
  have h0 : (‖ξ‖:ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
  field_simp
  ring

lemma oscillation_wave (hk : Dual b k) (hξ : Dual b ξ) (hξ' : 0 < ‖ξ‖) :
    wave b (Y.grad (‖ξ‖⁻¹ • k) (‖ξ‖⁻¹ • ξ)) (Y.oscillation k ξ) (2*Real.pi*‖ξ‖) := by
  let a := Y.phase (‖ξ‖⁻¹ • k) (‖ξ‖⁻¹ • ξ)
  let R := (2*Real.pi*‖ξ‖ : ℝ)
  refine ⟨?_,Y.periodic_oscillation hk hξ,?_,?_⟩
  · rw [Y.scaled_phase k ξ hξ']
    exact (((Complex.ofRealCLM.contDiff.comp (Smooth.smooth a)).mul contDiff_const).mul contDiff_const).cexp
  · intro x
    simp only [oscillation,char,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  · intro x i
    rw [Y.scaled_phase k ξ hξ']
    have he := (((Complex.ofRealCLM.hasFDerivAt.comp x
      (Smooth.diff a x).hasFDerivAt).mul_const (R:ℂ)).mul_const Complex.I).cexp
    change fderiv ℝ (fun y => Complex.exp
      ((Complex.ofRealCLM ∘ a.val) y * (R:ℂ) * Complex.I)) x (unit i) =
      fderiv ℝ a.val x (unit i) • (Complex.I * (R:ℂ) * Complex.exp
        ((Complex.ofRealCLM ∘ a.val) x * (R:ℂ) * Complex.I))
    rw [he.fderiv]
    simp only [smul_apply,ContinuousLinearMap.comp_apply,
      smul_eq_mul,Complex.real_smul,Complex.ofRealCLM_apply]
    ring

end Lift
end HaefligerThurston.Prefix.Phase
