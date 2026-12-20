import Family.PNetInterface
import Family.PCode
import Family.PScales
import Family.PEntropy
import Family.PGrid
import Family.PJet
import Family.PBound

/-! Finite probes in dimension 2d. We sample on the H⁻⁶ scale and record the
weight, values and first partials to H⁻¹² accuracy. The representative of an
occupied code class is itself a controlled probe. -/
noncomputable section
namespace HTFamily.P
open Metric Filter

variable {d : ℕ} [NeZero d]

private lemma probeCode_close {C R t η : ℝ} {n : ℕ} (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hη : 0 < η)
    (ht : ∀ u : ℝ, 0 ≤ u → u ≤ t →
      2*C*u^2 + N d*η + (N d)^2*η*u ≤ (wh n^12)⁻¹)
    (ht' : ∀ u : ℝ, 0 ≤ u → u ≤ t →
      2*C*u + (N d)^2*η ≤ (wh n^6)⁻¹)
    (hw : 2*C*t + η ≤ (wh n)⁻¹)
    {m k : ℕ} {s : (I d → Fin m) → E d}
    (hs : ∀ j, s j ∈ closedBall (0 : E d) R)
    (hn : ∀ x ∈ closedBall (0 : E d) R, ∃ j, dist x (s j) ≤ t)
    {q : ℝ → Fin k}
    (hq : ∀ x y : ℝ, |x| ≤ C+R+1 → |y| ≤ C+R+1 → q x = q y → |x-y| ≤ η)
    {p v : ProbeCfg d C} (e : probeCode s q p = probeCode s q v) :
    probeClose p v R n := by
  intro x hx
  obtain ⟨i,hi⟩ := hn x hx
  have main {g h : D d} (hg : ctrl C g) (hh : ctrl C h)
      (he : ∀ a j, q (jet g (s i) a j) = q (jet h (s i) a j)) :
      dist (g x) (h x) ≤ (wh n^12)⁻¹ ∧
      ‖fderiv ℝ (g : E d → E d) x - fderiv ℝ (h : E d → E d) x‖ ≤ (wh n^6)⁻¹ := by
    obtain ⟨hv,hd⟩ := probe_est hg hh x (s i) hη.le (fun a j =>
      hq _ _ (probe_jbound hC hR hg (hs i) a j)
        (probe_jbound hC hR hh (hs i) a j) (he a j))
    exact ⟨hv.trans (ht _ dist_nonneg hi), hd.trans (ht' _ dist_nonneg hi)⟩
  have e' := congrFun e i
  have eg := main p.cg v.cg (fun a j =>
    congrFun (congrFun (congrArg Prod.fst e') a) j)
  have eh := main p.ch v.ch (fun a j =>
    congrFun (congrFun (congrArg (fun z => z.2.1) e') a) j)
  refine ⟨eg.1,eh.1,eg.2,eh.2,?_⟩
  have hR' : C ≤ C+R+1 := by linarith
  have h0 := hq (p.w (s i)) (v.w (s i)) ((p.cw _).trans hR')
    ((v.cw _).trans hR') (congrArg (fun z => z.2.2) e')
  have h1 := (p.lw x (s i)).trans (mul_le_mul_of_nonneg_left hi (zero_le_one.trans hC))
  have h2 := (v.lw x (s i)).trans (mul_le_mul_of_nonneg_left hi (zero_le_one.trans hC))
  rw [abs_le] at h0 h1 h2 ⊢
  constructor <;> linarith only [hw,h0,h1,h2]

/-- The logarithmic size is at most a constant times H^(12d+1). -/
theorem probe_net : ProbeNet d := by
  intro C R hC hR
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
  obtain ⟨t,η,ht,ht1,hη,hη1,et,eη,hval,hder,hw⟩ := probe_scales (d:=d) hC hX
  obtain ⟨m,_,hm,s,hs,hn⟩ := probe_grid (d:=d) hR ht ht1
  obtain ⟨k,_,hk,q,hq⟩ := HTNegative.probe_quant hY hη hη1
  obtain ⟨S,hS,hrep⟩ := probe_representatives (C:=C) (probeCode s q)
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
  refine ⟨S, (Nat.cast_le.mpr hS).trans (hcard _ hX m k hm' hk'), ?_⟩
  intro p
  obtain ⟨v,hv,e⟩ := hrep p
  exact ⟨v,hv,probeCode_close hC hR hη hval hder hw hs hn hq e⟩

end HTFamily.P
