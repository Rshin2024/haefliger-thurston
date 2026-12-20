import Orbit.PDefs
import Orbit.PConcentration
import Orbit.FTotal

/-! Simultaneous selection of tones for every controlled probe and observation. -/
namespace HTOrbit.P
open Filter

variable {d : Shape}

private lemma select_card {C K : ℝ} {n J : ℕ} {G : Grid d n}
    (s : Finset (ProbeCfg G C J))
    (hs : (s.card : ℝ) ≤ Real.exp (K * wh n ^ (6*d.n+1))) :
    (Fintype.card (↥s × ObsKind d) : ℝ) ≤
        Real.exp ((K + Fintype.card (ObsKind d)) * wh n ^ (6*d.n+1)) := by
  rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, add_mul, Real.exp_add]
  apply mul_le_mul hs _ (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have hw : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  apply le_trans _ (Real.add_one_le_exp _)
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hw)).trans
    (le_add_of_nonneg_right zero_le_one)

private lemma select_avg {Ω : Type} [Fintype Ω] [Nonempty Ω] {f g : Ω → ℝ} {η : ℝ}
    (h : ∀ z, |f z - g z| ≤ η) : |avg f - avg g| ≤ η := by
  have hc : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg, avg, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hc,
    div_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Ω, η := Finset.sum_le_sum fun z _ => h z
    _ = η * Fintype.card Ω := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Approximate both the observation and its average by a net point,
reserving one third of the error for concentration on the net. -/
theorem choose_selection (d : Shape) (hnet : probeNet d) (hi : Influence d)
    (ht : Transfer d) : Selection d := by
  classical
  intro x r β a L C J ε hr hβ ha hL hC hε
  have hR : 1 ≤ radius x r C := by unfold radius; linarith [norm_nonneg x]
  have he : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, transfer⟩ := ht x r β a L C J (ε/3) hr hβ ha hL hC he
  obtain ⟨K, _, net⟩ := hnet J C (radius x r C) L δ hC hR hL hδ
  obtain ⟨b, hb, influence⟩ := hi x r β a L C J hr hβ ha hL hC
  have conc := wave_concentration (d := d) (K + Fintype.card (ObsKind d)) b (ε/3) hb he
  filter_upwards [net, transfer, conc] with n hn ht' hc
  intro G Ω instΩ hΩ u hG hu
  obtain ⟨S, hS, near⟩ := hn (G := G) hG.total_abs_le hG.total_lip
  let F := fun t : ↥S × ObsKind d => fun z : Cell d n → Ω =>
    obs t.1.val t.2 (sample u z)
  have valid (z : Cell d n → Ω) : ∀ i, Valid n (sample u z i) :=
    fun i => hu (z i)
  obtain ⟨z, hz⟩ := hc Ω (↥S × ObsKind d) F (select_card S hS)
    (fun t y y' i h => influence hG t.1.val t.2 (sample u y) (sample u y')
      (valid y) (valid y') i (fun j hj => congrArg u (h j hj)))
  refine ⟨sample u z, valid z, fun q => ⟨z q, rfl⟩, ?_⟩
  intro p k
  obtain ⟨q, hq, hpq⟩ := near p
  have h₁ := ht' hG _ (valid z) p q hpq k
  have h₂ := hz (⟨q, hq⟩, k)
  change |obs q k (sample u z) - avg (fun y => obs q k (sample u y))| ≤ ε/3 at h₂
  have h₃ : |avg (fun y => obs p k (sample u y)) - avg (fun y => obs q k (sample u y))| ≤
      ε/3 := select_avg fun y => ht' hG _ (valid y) p q hpq k
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁, h₂, h₃]

end HTOrbit.P
