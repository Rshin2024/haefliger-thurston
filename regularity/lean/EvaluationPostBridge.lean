import EvaluationPostProfile
/-!
# Interpreting the actual two-input estimates in Rapid.gauge
-/
noncomputable section
namespace HaefligerThurston.Post
open Smooth Width Evaluation Filter Rapid
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {G F : Family ι} {U V : Maps ι (Two ι)}

def Values (G : Family ι) (U : Maps ι (Two ι)) :=
  ∀ p, Rapid.act (G p) = U (data p)

lemma unit_values (ι : Type) [Fintype ι] [DecidableEq ι] :
    Values (1 : Family ι) (fixed ι (Two ι)) := fun _ => rfl

lemma to_time {A : ℕ} {δ : ℝ} (hd : 0 < δ) (p : Batch ι)
    (h : SmallAt (data p) (fun w => δ⁻¹*w.val⁻¹^A)) :
    p.u.val * p.w.val⁻¹^A ≤ δ := by
  change p.u.val * (δ⁻¹*p.w.val⁻¹^A) ≤ 1 at h
  rw [mul_left_comm,inv_mul_le_iff₀ hd,mul_one] at h
  exact h

theorem controlled (h : Error n U V) (hg : Values G U) (hf : Values F V) :
    ∃ L c, Cheap c ∧ ∀ r : ℕ, ∃ b, Cheap b ∧
      ∀ (p : Batch ι) M, 1 ≤ M → Low (data p) L → SmallAt (data p) c →
      High (data p) 1 (r+L) 0 M →
      Rapid.Size (Rapid.act (G p) - Rapid.act (F p)) r (b p.w * p.u.val^n * M) := by
  obtain ⟨L,A,δ,hδ,he⟩ := finite_estimates
    (k:=fun _ : Unit => n) (G:=fun _ => U) (F:=fun _ => V) (fun _ => h)
  refine ⟨L,_,Cheap.monomial (inv_pos.mpr hδ).le A,fun r => ?_⟩
  obtain ⟨a,C,hC,hq⟩ := he r
  have hn : 0 ≤ normCost ι r := by unfold normCost;positivity
  refine ⟨_,Cheap.monomial (mul_nonneg hn hC) a,fun p M hM hl hs hh => ?_⟩
  have e := hq (data p) M hM (to_time hδ p hs) hl hh ()
  have hd : Difference (Rapid.act (G p)) (Rapid.act (F p)) r
      (p.u.val^n * (C*p.w.val⁻¹^a*M)) := by rw [hg,hf];exact e
  have hu := p.u.property.1
  have hw := p.w.property.1
  have h' := hd.frechet (by positivity) ((Rapid.smooth _).sub (Rapid.smooth _))
  rw [show normCost ι r * (p.u.val^n * (C*p.w.val⁻¹^a*M)) =
    normCost ι r * C * p.w.val⁻¹^a * p.u.val^n * M by ring] at h'
  exact h'

theorem gap_of_error (h : Error n U V) (hg : Values G U) (hf : Values F V) : Gap n G F := by
  obtain ⟨L,c,hc,e⟩ := controlled h hg hf
  intro r
  obtain ⟨b,hb,q⟩ := e r
  refine ⟨_,hb,?_⟩
  filter_upwards [low_later ι (r+L),time_later ι hc] with p hp ht
  have z := q p 1 le_rfl (hp.down (by omega)) ht hp
  rw [mul_one] at z
  exact z

theorem lost_of_error (h : Error n U (fixed ι (Two ι))) (hg : Values G U) : Lost G := by
  obtain ⟨L,c,hc,e⟩ := controlled h hg (unit_values ι)
  refine ⟨L,c,hc,fun r => ?_⟩
  obtain ⟨b,hb,q⟩ := e r
  refine ⟨_,hb,fun p M hM hl ht hh => ?_⟩
  have h' : Rapid.Size (move (G p)) r (b p.w * p.u.val^n * M) := q p M hM hl ht hh
  exact (gauge_le h').trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (hb.nn _) (pow_le_one₀ p.u.property.1.le p.u.property.2))
    (zero_le_one.trans hM))

lemma raw_low (h : Error n U (fixed ι (Two ι))) (hg : Values G U) :
    Decay n G := (gap_of_error h hg (unit_values ι)).rel

end HaefligerThurston.Post
