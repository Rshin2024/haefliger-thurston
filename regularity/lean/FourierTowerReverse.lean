import FourierTowerArray
import FactorRealReverse
/-!
# Signed motion and genuine inverse lifts

The high inverse estimate uses the actual differentiated inverse
identity. Only the forward first-order displacement must be small.
The argument is independent of spatial support.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Smooth AffinePlot.Sheets Real
open scoped Topology ContDiff
variable {ι J I : Type} [Fintype ι] [DecidableEq ι] {g : Lifts ι}
    {A B E : ℝ} {r : ℕ} {p : Bootstrap.Parameters}
    {f : Family J p} {V : Row J → Set (Lifts ι)}

omit [DecidableEq ι] in
lemma small_map (h : torusGauge g 1 ≤ 1/2) :
    Factor.Coordinates.SmallMap (asLift g).h (displacement g) := by
  refine ⟨fun x => ?_,(regular g).smooth,action_smooth g⁻¹,fun x => ?_⟩
  · rw [asLift_apply,displacement,Pi.sub_apply,id_eq,add_sub_cancel]
  · rw [←norm_iteratedFDeriv_one]
    exact (Tame.size g 1 x 1 le_rfl).trans h

omit [DecidableEq ι] in
lemma reverse_first (h : torusGauge g 1 ≤ 1/2) :
    torusGauge g⁻¹ 1 ≤ 2*torusGauge g 1 := by
  have u := small_map h
  have e : displacement g⁻¹ = -(displacement g ∘ action g⁻¹) := u.inv_eq
  have a := Tame.gauge_nn g 1
  apply torusGauge_le
  rw [e]
  intro x i hi
  rw [iteratedFDeriv_neg_apply,norm_neg]
  interval_cases i
  · rw [norm_iteratedFDeriv_zero]
    exact (Tame.size g 1 _).value.trans (by linarith)
  · rw [norm_iteratedFDeriv_one,fderiv_comp _ ((regular g).smooth.differentiable (by simp) _)
      ((action_smooth g⁻¹).differentiable (by simp) _)]
    have hh := Tame.size g 1 (action g⁻¹ x) 1 le_rfl
    rw [norm_iteratedFDeriv_one] at hh
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hh (Cut.derivatives h x) (norm_nonneg _) a).trans_eq (mul_comm _ _))

def inverseCost (ι : Type) [Fintype ι] (r : ℕ) (B : ℝ) :=
  (r.factorial:ℝ) * B * (Factor.Coordinates.reverseLimit ι B r)^r

lemma inverse_fixed (h : torusGauge g 1 ≤ 1/2)
    (hb : 0≤B) (he : 0≤E) (he' : E≤1) (u : torusGauge g r ≤ B*E) :
    torusGauge g⁻¹ r ≤ inverseCost ι r B * E := by
  have a := small_map h
  have e : displacement g⁻¹ = -(displacement g ∘ action g⁻¹) := a.inv_eq
  let D := Factor.Coordinates.reverseLimit ι B r
  have hd : 1≤D := (by norm_num : (1:ℝ)≤2).trans (Factor.Coordinates.reverseLimit_ge _ _)
  have hf := (Tame.size g r).mono le_rfl u
  have hc := a.reverse_bdd (q:=r) hb he he' (fun j hj x => hf x j hj) r le_rfl
  apply torusGauge_le
  rw [e]
  intro x i hi
  rw [iteratedFDeriv_neg_apply,norm_neg]
  have hj (j : ℕ) (hj : 1≤j) (hk : j ≤ i) : ‖iteratedFDeriv ℝ j (action g⁻¹) x‖ ≤ D^j :=
    (hc j hj (by omega) x).trans (le_self_pow₀ hd (by omega))
  apply (norm_iteratedFDeriv_comp_le (n:=i) (regular g).smooth (action_smooth g⁻¹)
    (by simp) x ((hf _).mono hi le_rfl) hj).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hi))
    (mul_nonneg hb he)) (pow_le_pow_right₀ hd hi) (by positivity) (by positivity)).trans
  exact le_of_eq (by unfold inverseCost D;ring)

def signed (V : Row J → Set (Lifts ι)) (q : Row J) :=
  {g | g ∈ V q ∨ g⁻¹ ∈ V q}

omit [DecidableEq ι] in
lemma signed_closed (V : Row J → Set (Lifts ι)) : Closed (signed V) := by
  intro q g h
  change _ ∨ _ at h
  rcases h with h|h
  · exact Or.inr (by rwa [inv_inv])
  · exact Or.inl h

namespace Motion
variable (u : Motion f V)
include u

omit [DecidableEq ι] in
lemma half (h : ∀ ν, 3 ≤ f.clock.first ν) (q : Row J) (g : Lifts ι) (hg : g ∈ V q) :
    torusGauge g 1 ≤ 1/2 := by
  have hT := (h q.1).trans (f.clock.base q)
  rw [←f.time] at hT
  apply (u.low q g hg).trans
  rw [neg_div,exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (f.T q/3)])

omit [DecidableEq ι] in
lemma signed_low (h : ∀ ν, 3 ≤ f.clock.first ν) (q : Row J)
    (g : Lifts ι) (hg : g ∈ signed V q) :
    torusGauge g 1 ≤ 2*exp (-(1/3)*f.clock.T q) := by
  rw [←f.time,show -(1/3)*f.T q= -(f.T q)/3 by ring]
  rcases hg with a|a
  · exact (u.low _ _ a).trans (by linarith [exp_pos (-f.T q/3)])
  · have e := reverse_first (u.half h q _ a)
    rw [inv_inv] at e
    exact e.trans (mul_le_mul_of_nonneg_left (u.low _ _ a) (by norm_num))

theorem signed_uniform (h : ∀ ν, 3 ≤ f.clock.first ν) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q, ∀ g ∈ signed V q, torusGauge g r ≤ C*exp (-(1/10)*f.T q) := by
  obtain ⟨C,hC,he⟩ := u.uniform r
  refine ⟨max C (inverseCost ι r C),hC.trans (le_max_left _ _),fun q g hg => ?_⟩
  rcases hg with a|a
  · exact (he _ _ a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · have e := inverse_fixed (u.half h q _ a) (zero_le_one.trans hC) (exp_pos _).le
      (exp_le_one_iff.mpr (by linarith [f.pos q])) (he _ _ a)
    rw [inv_inv] at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

end Motion
end HaefligerThurston.Fourier.Tower
