import Family.WPInterface
import Family.PNet
import Family.PConcentration

/-! A deterministic choice of valid tones simultaneously controlling every
observation on the full class of bounded probes. -/
noncomputable section
namespace HTFamily.P
open Filter

variable {d : ℕ}

private lemma select_card {C K : ℝ} {n : ℕ} (s : Finset (ProbeCfg d C))
    (hs : (s.card : ℝ) ≤ Real.exp (K * wh n ^ (12*d+1))) :
    (Fintype.card (↥s × ObsKind d) : ℝ) ≤
        Real.exp ((K + Fintype.card (ObsKind d)) * wh n ^ (12*d+1)) := by
  rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, add_mul, Real.exp_add]
  apply mul_le_mul hs _ (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have hw : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  apply le_trans _ (Real.add_one_le_exp _)
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hw)).trans
    (le_add_of_nonneg_right zero_le_one)

/-- Split the target error among transfer to a finite net, the deviation
from the finite average and the bias of that average. -/
theorem grid_pick [NeZero d] (hi : Influence d) (he : Expected d)
    (ht : Transfer d) (hTone : ToneExists d) : GridPick d := by
  classical
  intro x r β a L C ε hr hβ ha hL hC hε
  have hR : 1 ≤ waveRadius x r C := by unfold waveRadius; linarith [norm_nonneg x]
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨K,_,net⟩ := probe_net (d:=d) C _ hC hR
  obtain ⟨b,hb,influence⟩ := hi x r β a L C hr hβ ha hL hC
  obtain ⟨η,hη,bias⟩ := he x r β a L C (ε/3) hr hβ ha hL hC hδ
  have mesh := ht x r β a L C (ε/3) hr hβ ha hL hC hδ
  have conc := wave_concentration (d:=d) (K + Fintype.card (ObsKind d)) b (ε/3) hb hδ
  filter_upwards [net, hTone C η hC hη, bias, mesh, conc] with n hn hu he' ht' hc
  rcases hn with ⟨S,hS,close⟩
  rcases hu with ⟨Ω,hΩ,hne,u,law⟩
  intro G ok
  let F := fun t : ↥S × ObsKind d => fun z : Cell d n → Ω =>
    obs t.1.val t.2 G (sample u z)
  have valid (z : Cell d n → Ω) : ∀ i, Valid n (sample u z i) :=
    fun i => law.valid (z i)
  obtain ⟨z,hz⟩ := hc Ω (↥S × ObsKind d) F (select_card S hS)
    (fun t z z' i h =>
      influence ok t.1.val t.2 (sample u z) (sample u z') (valid z) (valid z') i
        (fun j hj => congrArg u (h j hj)))
  refine ⟨sample u z, valid z, ?_⟩
  intro p k
  obtain ⟨q,hq,hpq⟩ := close p
  have h₁ := ht' ok _ (valid z) p q hpq k
  have h₂ := hz (⟨q,hq⟩,k)
  have h₃ := he' ok law q k
  change |obs q k G (sample u z) - avg (fun z => obs q k G (sample u z))| ≤ ε/3 at h₂
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

end HTFamily.P
