import FourierTowerInverse
/-!
# Signed old products and fixed-order control on their inverses

Products may mix either sign in any order. Their first-order chart
is determined by the common age budget and the initial time alone.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Real AffinePlot.Sheets
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {A r : ℕ} {p : Bootstrap.Parameters}
  {f : Family J p} {V : Row J → Set (Lifts ι)} {ν : J} {δ : ℝ}

namespace Motion
variable (u : Motion f V) (h : ∀ ν, 3 ≤ f.clock.first ν)
include u h

omit [DecidableEq ι] in
theorem signed_small (hd : 0<δ) (hb : Budget (2*A) δ (f.clock.first ν))
    {g : Lifts ι} (a : Actor (signed V) ν A g) : torusGauge g 1 ≤ δ := by
  obtain ⟨l,hl,rfl⟩ := a
  have e := hl.budget f.clock (r:=1) (d:=1/3) (by norm_num) (by norm_num : (0:ℝ)≤2)
    (fun i g hg => u.signed_low h (ν,i) g hg)
  have he : total 1 (elements l) ≤ log (1+δ) := by
    apply e.trans
    apply le_trans _ hb
    push_cast
    exact le_of_eq (by ring)
  have hh := (first_product _).trans (exp_le_exp.mpr he)
  rw [exp_log (by positivity)] at hh
  linarith

theorem signed_high (A r : ℕ) : ∃ K : ℝ, 1≤K ∧
    ∀ ν, ∀ g : Lifts ι, Actor (signed V) ν A g → torusGauge g r ≤ K := by
  obtain ⟨C,hC,e⟩ := u.signed_uniform h r
  let d := (1:ℝ)/10
  have hd : 0<d := by unfold d;positivity
  let B := (A:ℝ)*(C*1)*(1-exp (-d))⁻¹
  obtain ⟨K,hK,hb⟩ := finite_sum_cost ι r B
  refine ⟨K,hK,fun ν g hg => ?_⟩
  obtain ⟨w,hw,rfl⟩ := hg
  apply hb
  have hh : total r (elements w) ≤
      (A:ℝ)*(C*exp (-d*f.clock.first ν))*(1-exp (-d))⁻¹ := by
    apply hw.budget f.clock hd (zero_le_one.trans hC)
    intro i v hv;rw [←f.time];exact e _ _ hv
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _
    (inv_nonneg.mpr (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hd.le))))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
      (zero_le_one.trans (f.clock.unit ν)))) (zero_le_one.trans hC)) (Nat.cast_nonneg _)

end Motion

omit [DecidableEq ι] in
lemma Actor.signed_mem {g : Lifts ι} (u : Actor V ν A g) : Actor (signed V) ν A g := by
  obtain ⟨l,hl,rfl⟩ := u
  exact ⟨l,⟨hl.limit,fun x hx => Or.inl (hl.source x hx)⟩,rfl⟩

namespace Problem.Run
universe v
variable {D : Type v} {P : Problem ι D} {a : J → Bootstrap.Seed p D}
  {α : ℝ} (u : P.Run a A α)

omit [DecidableEq ι] in
lemma clock_start (ν : J) : u.family.clock.first ν = (a ν).T₀ := by
  change p.κ^0 * (a ν).T₀ = _;rw [pow_zero,one_mul]

theorem both (ht : ∀ ν, 3 ≤ (a ν).T₀) (r : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∀ q, ∀ g ∈ u.actors q,
      torusGauge g r ≤ C ∧ torusGauge g⁻¹ r ≤ C := by
  have hh (ν) : 3 ≤ u.family.clock.first ν := by rw [u.clock_start];exact ht ν
  obtain ⟨C,hC,h⟩ := u.motion.signed_high hh A r
  refine ⟨C,hC,fun q g hg => ?_⟩
  have e := (u.actor hg).signed_mem
  exact ⟨h _ _ e,h _ _ (e.inv (signed_closed _))⟩

end Problem.Run
end HaefligerThurston.Fourier.Tower
