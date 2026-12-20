import PrefixPhaseGeometry
import RapidNorm
/-!
# Linear use of the highest derivative in the Fourier mode estimate

Use interpolation once on the first derivative. Each differentiated
factor then spends exactly one H per further spatial derivative.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open Smooth Evaluation
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Frame ι} {x : Space ι}
    {H A B : ℝ} {r : ℕ} {f : Fun ι}

lemma at_product (hH : 1 ≤ H) (_hA : 0 ≤ A) {u : ι → Fun ι}
    (h : ∀ i, At H r 0 A (u i) x) (T : Finset ι) :
    At H r 0 ((2^r*A)^T.card) (∏ i ∈ T, u i) x := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,pow_zero,Finset.prod_empty]
    exact K_at hH _ _ (show |(1:ℝ)| ≤ 1 by simp) _
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,pow_succ',mul_assoc]
    exact (h i).mul ih hH

lemma at_scaled {c : ℝ} (hH : 1 ≤ H) (h : At H r 0 A f x) (hc : |c| ≤ 1) :
    At H r 0 A (K ι c * f) x :=
  (h.scale c).enlarge (zero_le_one.trans hH) (mul_le_of_le_one_left h.nn hc)

lemma interpolate_low (hH : 1 ≤ H) (hA : 1 ≤ A)
    (h0 : ∀ x, |value x f| ≤ A) (hh : All 1 r 0 (H^r) f) :
    All H r 0 (8^(r*r)*A) f := by
  let u := K ι A⁻¹*f
  have ha := zero_lt_one.trans_le hA
  have u₀ (x : Space ι) : |value x u| ≤ 1 := by
    rw [show u = K ι A⁻¹*f from rfl,map_mul,value_K,abs_mul,abs_of_pos (inv_pos.mpr ha)]
    exact (mul_le_mul_of_nonneg_left (h0 x) (inv_pos.mpr ha).le).trans_eq (inv_mul_cancel₀ ha.ne')
  have hu : All 1 r 0 (H^r) u := by
    intro x
    apply ((hh x).scale A⁻¹).enlarge zero_le_one
    rw [abs_of_pos (inv_pos.mpr ha)]
    exact mul_le_of_le_one_left (by positivity) ((inv_le_one₀ ha).mpr hA)
  have eq : K ι A * u = f := by
    apply Subtype.ext;funext y
    exact mul_inv_cancel_left₀ ha.ne' (f.val y)
  intro y
  have k := (interpolate hH u₀ hu y).scale A
  rwa [abs_of_pos ha,eq,mul_comm A] at k

namespace Lift
variable (Y : Lift b)

lemma J_low (i j : ι) (h : ∀ y, ‖fderiv ℝ Y.h y‖ ≤ A) (x : Space ι) :
    |value x (Y.J i j)| ≤ A := by
  rw [Y.J_apply,←Real.norm_eq_abs]
  have e := (PiLp.norm_apply_le (fderiv ℝ Y.h x (unit j)) i).trans
    ((fderiv ℝ Y.h x).le_opNorm _)
  rw [unit_norm,mul_one] at e
  exact e.trans (h x)

lemma J_high (i j : ι) (h : Frechet (r+1) B (fun y => Y.h y - y)) :
    All 1 r 0 (1+B) (Y.J i j) := by
  intro y l hl
  have h' : ‖iteratedFDeriv ℝ (l.length+1) Y.h y‖ ≤ 1+B := by
    have e := Rapid.id_bound (l.length+1) (E:=Space ι) (by omega) y
    have hu := h y (l.length+1) (by omega)
    have eq : (⇑Y.h - id) = fun z => Y.h z - z := rfl
    rw [←eq,iteratedFDeriv_sub (Y.smooth.of_le (by simp)) contDiff_id,Pi.sub_apply] at hu
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hu e).trans_eq (add_comm ..))
  rw [one_pow,mul_one,J,←jet_cons]
  apply (jet_le _ _ _).trans
  have he := (EuclideanSpace.proj (𝕜:=ℝ) i).norm_iteratedFDeriv_comp_left
    Y.smooth.contDiffAt (show ((l.length+1:ℕ):WithTop ℕ∞) ≤ ∞ by simp) (x:=y)
  exact he.trans ((mul_le_of_le_one_left (norm_nonneg _) (proj_norm i)).trans h')

lemma J_all (hA : 1 ≤ A) (hH : 1 ≤ H)
    (h : ∀ y, ‖fderiv ℝ Y.h y‖ ≤ A) (he : H^r = 1+B)
    (hh : Frechet (r+1) B (fun y => Y.h y-y)) (i j : ι) :
    All H r 0 (8^(r*r)*A) (Y.J i j) :=
  interpolate_low hH hA (Y.J_low i j h) (by rw [he];exact Y.J_high i j hh)

def detPrice (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) : ℝ :=
  Fintype.card (Equiv.Perm ι) * (2^r:ℝ)^Fintype.card ι

lemma J_det (hH : 1 ≤ H) (hA : 0 ≤ A) (h : ∀ i j, At H r 0 A (Y.J i j) x) :
    At H r 0 (detPrice ι r * A^Fintype.card ι) Y.jacobian x := by
  have e (σ : Equiv.Perm ι) :
      At H r 0 ((2^r*A)^Fintype.card ι)
        (K ι ((Equiv.Perm.sign σ : ℤ):ℝ) * ∏ i, Y.J (σ i) i) x := by
    apply at_scaled hH
    · exact at_product hH hA (fun i => h (σ i) i) Finset.univ
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with a|a <;> rw [a] <;> norm_num
  have q := At.sum (s:=Finset.univ) (fun σ _ => e σ)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_pow,← mul_assoc] at q
  exact q

lemma grad_bound (hH : 1 ≤ H) (hA : 1 ≤ A) (h : ∀ i j, At H r 0 A (Y.J i j) x)
    {k u : Space ι} (hk : ‖k‖ ≤ 1) (hu : ‖u‖ = 1) (i : ι) :
    At H r 0 ((1+Fintype.card ι)*A) (Y.grad k u i) x := by
  have ea (v : Space ι) (hv : ‖v‖ ≤ 1) (j : ι) : |v j| ≤ 1 :=
    (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le v j).trans hv)
  have e := At.sum (s:=Finset.univ) (fun j _ => at_scaled hH (h j i) (ea u hu.le j))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  rw [Y.grad_formula,add_mul,one_mul]
  exact (K_at hH r 0 ((ea k hk i).trans hA) x).sub e

end Lift
end HaefligerThurston.Prefix.Phase
