import HigherRealSupportMap

/-! Returning the ambient interval calculation to the support-region
Lie algebras and their actual exponent quotients. -/

noncomputable section
namespace HaefligerThurston.WeightedJets
open Module WeightedCE WeightedCE.Grading Sharp
open Sharp.Laurent

variable {A R : Type} [CommRing A] [Algebra ℚ A] [DecidableEq R] [Fintype R]
    {B : Chart R A} {I J : Ideal A} {S T : Submodule ℚ (R → A)}
    (s : Region B S) (t : Region B T) (i : Region B (Jets.fields R I))
    (j : Region B (Jets.fields R J)) {a b N U : ℤ} {k : ℕ}

lemma incl_injective : Function.Injective (incl s).chain :=
  ExteriorAlgebra.map_injective_field
    (LinearMap.ker_eq_bot.mpr (Function.LeftInverse.injective (trim_incl s)))

lemma incl_comp (h : S ≤ T) (v : E (Laurent s)) :
    (incl t).chain ((Sharp.Laurent.compare t s h).chain v) = (incl s).chain v := by
  have e (x : Laurent s) : (incl t).f ((Sharp.Laurent.compare t s h).f x) = (incl s).f x := by
    induction x using Sharp.Laurent.induction s with
    | zero => simp
    | add _ _ h k => rw [map_add,map_add,map_add,h,k]
    | one n w =>
      change (incl t).f (includeSeries t s h (pure s n w)) = _
      rw [inc_pure,incl_pure,incl_pure];rfl
  unfold GradedMap.chain
  simp only [AlgHom.toLinearMap_apply]
  induction v using CliffordAlgebra.left_induction with
  | algebraMap c => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | ι_mul v x h =>
    rw [map_mul,map_mul,map_mul,ExteriorAlgebra.map_apply_ι,ExteriorAlgebra.map_apply_ι,ExteriorAlgebra.map_apply_ι,e,h]

lemma incl_band {z : E (Laurent s)} (hz : z ∈ (grading s).band a N k) :
    (incl s).chain z ∈ (weights B).band a N k := by
  obtain ⟨w,hw,rfl⟩ := hz
  exact ⟨_,(incl s).send_pos hw,((incl s).commutes_cut N hw).symm⟩

lemma incl_bd (ha : 0 ≤ a) {z : E (Laurent s)} (hz : z ∈ (grading s).band a N k) :
    (incl s).chain ((grading s).bd N z) = (weights B).bd N ((incl s).chain z) := by
  rw [bd,LinearMap.comp_apply,bd,LinearMap.comp_apply,
    (incl s).commutes_cut N (d_pos ha (band_pos hz))]
  exact congrArg ((weights B).cut N) ((incl s).lie.chain (pos_degree (band_pos hz))).symm

lemma incl_interval {z : E (Laurent i)} (hz : z ∈ (grading i).band a N k) :
    (incl i).chain z ∈ (weights B).interval (localFields B I) a N k :=
  ⟨incl_band i hz,map_mem (incl i).f (fun x _ => incl_land _ x) (pos_degree (band_pos hz))⟩

lemma incl_trim_chain {y : E (Total B)} (hy : y ∈ W (localFields B I) k) :
    (incl i).chain (ExteriorAlgebra.map (trim i) y) = y :=
  map_comp_on (fun _ h => incl_trim i h) hy

lemma support_transfer (h : Jets.fields R I ≤ Jets.fields R J)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (step : ∀ z ∈ (weights B).interval (localFields B I) a N k,
      (weights B).bd N z = 0 → ∃ y ∈ (weights B).interval (localFields B J) b U (k+1),
      (weights B).bd U y = (weights B).cut U z)
    (z : E (Laurent i)) (hz : z ∈ (grading i).band a N k) (hc : (grading i).bd N z = 0) :
    ∃ y ∈ (grading j).band b U (k+1), (grading j).bd U y =
      (grading j).cut U ((Sharp.Laurent.compare j i h).chain z) := by
  obtain ⟨v,hv,he⟩ := step _ (incl_interval i hz) (by rw [←incl_bd i ha hz,hc,map_zero])
  refine ⟨_,trim_band j hv.1,incl_injective j ?_⟩
  rw [incl_bd j hb (trim_band j hv.1),incl_trim_chain j hv.2,he,
    (incl j).commutes_cut U ((Sharp.Laurent.compare j i h).send_pos (band_pos hz)),incl_comp]

variable {U₀ : Type} [LinearOrder U₀] [DenselyOrdered U₀]
    (F : U₀ → Ideal A) (hs : ∀ s, Jets.Stable B (F s))
    (hp : ∀ a b, a < b → Jets.Plateau (F a) (F b))
    {l m : U₀}

include hs hp in
theorem comparison (hl : l<m) (r : Region B (Jets.fields R (F l)))
    (v : Region B (Jets.fields R (F m))) (h : Jets.fields R (F l) ≤ Jets.fields R (F m)) :
    ∃ K : ℤ, 1 ≤ K ∧ ∀ b : ℤ, 1 ≤ b → ∀ a N U : ℤ, (K+1)*b ≤ a →
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card R → ((k : ℤ)*(U-1)<N ∨ U+K*b ≤ N) →
      ∀ z ∈ (grading r).band a N k, (grading r).bd N z = 0 →
        ∃ y ∈ (grading v).band b U (k+1), (grading v).bd U y =
          (grading v).cut U ((Sharp.Laurent.compare v r h).chain z) := by
  obtain ⟨K,hK,H⟩ := WeightedJets.compare B F hs hp l m hl
  refine ⟨K,hK,?_⟩
  intro b hb a N U hAb k hk hk' hw
  have hba : b ≤ a := (le_mul_of_one_le_left (by omega : 0 ≤ b)
    (by omega : 1 ≤ K+1)).trans hAb
  exact support_transfer r v h (by omega) (by omega) (H b hb _ _ _ hAb k hk hk' hw)

end HaefligerThurston.WeightedJets
