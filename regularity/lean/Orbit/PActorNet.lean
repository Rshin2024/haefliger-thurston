import Orbit.PActorInterface
import Orbit.PActorGrid

/-! A net of actual controlled maps, using values and derivatives at mesh sites. -/
noncomputable section
namespace HTOrbit.P
open Metric Filter ActorMesh

variable {d : Shape}

private lemma actorCode_close {C R t η : ℝ} {n : ℕ} (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hη : 0 < η)
    (ht : ∀ u : ℝ, 0 ≤ u → u ≤ t →
      2*C*u^2 + N d*η + (N d)^2*η*u ≤ (wh n^12)⁻¹)
    (ht' : ∀ u : ℝ, 0 ≤ u → u ≤ t →
      2*C*u + (N d)^2*η ≤ (wh n^6)⁻¹)
    {m k : ℕ} {s : (I d → Fin m) → E d}
    (hs : ∀ j, s j ∈ closedBall (0 : E d) R)
    (hn : ∀ x ∈ closedBall (0 : E d) R, ∃ j, dist x (s j) ≤ t)
    {q : ℝ → Fin k}
    (hq : ∀ x y : ℝ, |x| ≤ C+R+1 → |y| ≤ C+R+1 → q x = q y → |x-y| ≤ η)
    {f g : D d} (hf : ctrl C f) (hg : ctrl C g)
    (e : actorCode s q f = actorCode s q g) : actorClose f g R n := by
  intro x hx
  obtain ⟨i, hi⟩ := hn x hx
  obtain ⟨hv, hd⟩ := probe_est hf hg x (s i) hη.le (fun a j =>
    hq _ _ (probe_jbound hC hR hf (hs i) a j)
      (probe_jbound hC hR hg (hs i) a j) (congrFun (congrFun (congrFun e i) a) j))
  exact ⟨hv.trans (ht _ dist_nonneg hi), hd.trans (ht' _ dist_nonneg hi)⟩

/-- A finite net at scales H⁻¹² for values and H⁻⁶ for derivatives,
with logarithmic size at most a constant times H^(6n+1) in dimension n. -/
theorem actor_net (d : Shape) (C R : ℝ) (hC : 1 ≤ C) (hR : 1 ≤ R) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∃ S : Finset (D d),
      (S.card : ℝ) ≤ Real.exp (L * wh n ^ (6*d.n+1)) ∧
      (∀ f ∈ S, ctrl C f) ∧ ∀ f : D d, ctrl C f → ∃ g ∈ S, actorClose f g R n := by
  let Y := C + R + 1
  let A := 4*C + N d + (N d)^2 + 2
  let B := (4 * N d * R + 4 * Y) * A
  have hY : 1 ≤ Y := by unfold Y; linarith
  have hN : 0 ≤ N d := by unfold N; positivity
  have hA : 1 ≤ A := by unfold A; linarith [sq_nonneg (N d)]
  have hsite : 0 ≤ 4 * N d * R :=
    mul_nonneg (mul_nonneg (by norm_num) hN) (zero_le_one.trans hR)
  have hB : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hsite,hY]) hA
  obtain ⟨L,hL,hcard⟩ := probe_count d B hB
  refine ⟨L,hL,Eventually.of_forall ?_⟩
  intro n
  have hX : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  obtain ⟨t,η,ht,ht1,hη,hη1,et,eη,hval,hder⟩ := probe_scales (d:=d) hC hX
  obtain ⟨m,_,hm,s,hs,hn⟩ := probe_grid (d:=d) hR ht ht1
  obtain ⟨k,_,hk,q,hq⟩ := HTNegative.probe_quant hY hη hη1
  obtain ⟨S,hS,hctrl,hrep⟩ := actor_representatives (C:=C) (actorCode s q)
  have hm' : (m:ℝ) ≤ B * wh n ^ 6 := by
    apply hm.trans
    rw [div_eq_mul_inv, et, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by linarith only [hY]))
      (zero_le_one.trans hA)
  have hk' : (k:ℝ) ≤ B * wh n ^ 12 := by
    apply hk.trans
    rw [div_eq_mul_inv, eη, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hsite) (zero_le_one.trans hA)
  refine ⟨S, (Nat.cast_le.mpr hS).trans (hcard _ hX m k hm' hk'), hctrl, ?_⟩
  intro f hf
  obtain ⟨g,hg,e⟩ := hrep f hf
  exact ⟨g,hg,actorCode_close hC hR hη hval hder hs hn hq hf (hctrl g hg) e⟩

end HTOrbit.P
