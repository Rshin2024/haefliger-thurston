import Pair.PDefs
import Pair.PActorNet
import Pair.PFeatureNet

/-! Finite nets of probes, with simultaneous control over the frequency ball.
Each center uses actual controlled actors and a bounded Lipschitz template. -/
noncomputable section
namespace HTPair.P
open Filter Metric

private lemma probe_count_bound (J m k l : ℕ) {K X : ℝ} (hX : 1 ≤ X)
    (hm : (m : ℝ) ≤ Real.exp (K * X)) :
    ((m : ℝ) * ((m : ℝ)^J * k)) * ((m : ℝ) * ((m : ℝ)^J * k)) * l ≤
      Real.exp (((K + (J * K + k)) + (K + (J * K + k)) + l) * X) := by
  have hk : (k : ℝ) ≤ Real.exp (k * X) :=
    ((le_mul_of_one_le_right (Nat.cast_nonneg k) hX).trans
      (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)
  have hl : (l : ℝ) ≤ Real.exp (l * X) :=
    ((le_mul_of_one_le_right (Nat.cast_nonneg l) hX).trans
      (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)
  have hJ : (m : ℝ)^J ≤ Real.exp ((J * K) * X) := by
    rw [mul_assoc, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm _
  have h : (m : ℝ) * ((m : ℝ)^J * k) ≤ Real.exp ((K + (J * K + k)) * X) := by
    rw [add_mul, Real.exp_add, add_mul, Real.exp_add]
    exact mul_le_mul hm (mul_le_mul hJ hk (by positivity) (Real.exp_nonneg _))
      (by positivity) (Real.exp_nonneg _)
  rw [add_mul, Real.exp_add, add_mul, Real.exp_add]
  exact mul_le_mul (mul_le_mul h h (by positivity) (Real.exp_nonneg _))
    hl (by positivity) (by positivity)

/-- Choose a mask by approximating its actors at the mesh scales and its
template uniformly on the resulting bounded feature region. -/
theorem probe_net (d : Shape) (hf : FeatureClose d) : probeNet d := by
  classical
  intro J C R B δ hC hR hB hδ
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hd : 0 < δ / 2 := by positivity
  obtain ⟨A, hA, feats⟩ := hf J C R B (δ / 2 / C) hC hB (div_pos hd hc)
  obtain ⟨T, templates⟩ := feature_mask_net d J C A (δ / 2) hC hA hd
  obtain ⟨U, weights⟩ := feature_net (E d) C R δ hC hR hδ
  have hRC : R ≤ R + C := le_add_of_nonneg_right hc.le
  obtain ⟨K, hK, actors⟩ := actor_net d C (R + C) hC (hR.trans hRC)
  let L : ℝ := K + (J * K + T.card)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L + L + U.card, add_pos_of_pos_of_nonneg (add_pos hL hL) (Nat.cast_nonneg _), ?_⟩
  filter_upwards [actors, feats] with n ha hn
  intro G hG hLip
  obtain ⟨S, hS, controlled, cover⟩ := ha
  let M := (Fin J → ↥S) × ↥T
  let mask (z : M) : Mask d :=
    fun k y q => z.2.val.val (features G (fun j => (z.1 j).val) k y q)
  have valid (z : M) : Form G C J (mask z) :=
    ⟨fun j => (z.1 j).val, z.2.val.val, fun j => controlled _ (z.1 j).property,
      z.2.val.property.1, z.2.val.property.2, fun _ _ _ => rfl⟩
  have maskRep (W : Mask d) (hw : Form G C J W) : ∃ z : M, maskClose W (mask z) R n δ := by
    obtain ⟨F, H, hF, hH, hlip, heq⟩ := hw
    have rep (j : Fin J) : ∃ a : ↥S, actorClose (F j) a.val (R+C) n := by
      obtain ⟨g, hg, eq⟩ := cover _ (hF j)
      exact ⟨⟨g, hg⟩, eq⟩
    choose f hff using rep
    let F' : Fin J → D d := fun j => (f j).val
    obtain ⟨H', hH', appr⟩ := templates ⟨H, hH, hlip⟩
    refine ⟨(f, ⟨H', hH'⟩), ?_⟩
    intro k hk y hy q
    obtain ⟨ha, he⟩ := hn hG hLip F F' hF (fun j => controlled _ (f j).property) hff k hk y hy
    -- The frequency coordinate stays fixed while the actor tuple is rounded.
    have eq : dist (features G F k y q) (features G F' k y q) ≤ δ / 2 / C := by
      rw [features, features, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact he
    rw [heq k y q]
    change |H (features G F k y q) - H'.val (features G F' k y q)| ≤ δ
    have left : |H (features G F k y q) - H'.val (features G F k y q)| ≤ δ / 2 :=
      appr (features G F k y q) ha
    have right := (H'.property.2 _ _).trans ((le_div_iff₀' hc).mp eq)
    exact (abs_sub_le _ (H'.val (features G F k y q)) _).trans
      ((add_le_add left right).trans (by linarith))
  let Codes := ((↥S × M) × (↥S × M)) × ↥U
  let make (z : Codes) : ProbeCfg G C J :=
    let q := z.1
    let w := z.2.val
    ⟨q.1.1.val, q.2.1.val, mask q.1.2, mask q.2.2, w.val,
      controlled _ q.1.1.property, controlled _ q.2.1.property, valid q.1.2, valid q.2.2,
      w.property.1, w.property.2⟩
  refine ⟨Finset.univ.image make, ?_, ?_⟩
  · refine (Nat.cast_le.mpr (Finset.card_image_le (s := Finset.univ) (f := make))).trans ?_
    simp only [Finset.card_univ, Codes, M, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    have hw : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    exact probe_count_bound J S.card T.card U.card (one_le_pow₀ hw) hS
  intro p
  obtain ⟨g, hg, cg⟩ := cover _ p.cg
  obtain ⟨h, hh, ch⟩ := cover _ p.ch
  obtain ⟨w, cw⟩ := maskRep _ p.cW
  obtain ⟨v, cv⟩ := maskRep _ p.cV
  obtain ⟨u, hu, cu⟩ := weights ⟨p.w, p.cw, p.lw⟩
  let z : Codes := (((⟨g, hg⟩, w), (⟨h, hh⟩, v)), ⟨u, hu⟩)
  have sub : closedBall (0 : E d) R ⊆ closedBall 0 (R + C) := closedBall_subset_closedBall hRC
  exact ⟨make z, Finset.mem_image_of_mem make (Finset.mem_univ z),
    fun y hy => cg y (sub hy), fun y hy => ch y (sub hy), cw, cv,
    fun y hy => cu y (mem_closedBall_zero_iff.mp hy)⟩

end HTPair.P
