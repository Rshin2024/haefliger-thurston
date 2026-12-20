import Peak.PDefs
import Peak.PActorNet
import Peak.PFeatureNet

/-! Finite nets for pairs of controlled actors and masks. Each center is an
actual probe obtained by evaluating a template on a tuple of controlled maps. -/
noncomputable section
namespace Peak.P
open Filter Metric

private lemma pair_count (J m k : ℕ) {K X : ℝ} (hX : 1 ≤ X)
    (hm : (m : ℝ) ≤ Real.exp (K * X)) :
    ((m : ℝ) * ((m : ℝ)^J * k)) * ((m : ℝ) * ((m : ℝ)^J * k)) ≤
      Real.exp (((K + (J * K + k)) + (K + (J * K + k))) * X) := by
  have hk : (k : ℝ) ≤ Real.exp (k * X) :=
    ((le_mul_of_one_le_right (Nat.cast_nonneg k) hX).trans
      (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)
  have hJ : (m : ℝ)^J ≤ Real.exp ((J * K) * X) := by
    rw [mul_assoc, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm _
  have h : (m : ℝ) * ((m : ℝ)^J * k) ≤ Real.exp ((K + (J * K + k)) * X) := by
    rw [add_mul, Real.exp_add, add_mul, Real.exp_add]
    exact mul_le_mul hm (mul_le_mul hJ hk (by positivity) (Real.exp_nonneg _))
      (by positivity) (Real.exp_nonneg _)
  rw [add_mul, Real.exp_add]
  exact mul_le_mul h h (by positivity) (Real.exp_nonneg _)

/-- Choose a mask by approximating its actors at the mesh scales and its
template uniformly on the resulting bounded feature region. -/
theorem probe_net (d : Shape) (hf : FeatureClose d) : probeNet d := by
  classical
  intro J C R δ hC hR hδ
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hd : 0 < δ / 2 := by positivity
  obtain ⟨A, hA, feats⟩ := hf J C R (δ / 2 / C) hC (div_pos hd hc)
  obtain ⟨T, templates⟩ := feature_net J C A (δ / 2) hC hA hd
  obtain ⟨K, hK, actors⟩ := actor_net d C R hC hR
  let L : ℝ := K + (J * K + T.card)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L + L, add_pos hL hL, ?_⟩
  filter_upwards [actors, feats] with n ha hn
  intro G hG
  obtain ⟨S, hS, controlled, cover⟩ := ha
  let M := (Fin J → ↥S) × ↥T
  let mask (z : M) : Weight d :=
    fun k y => z.2.val.val (features G (fun j => (z.1 j).val) k y)
  have valid (z : M) : Form G C J (mask z) :=
    ⟨fun j => (z.1 j).val, z.2.val.val, fun j => controlled _ (z.1 j).property,
      z.2.val.property.1, z.2.val.property.2, fun _ _ => rfl⟩
  have near (W : Weight d) (hw : Form G C J W) : ∃ z : M, maskClose W (mask z) R n δ := by
    obtain ⟨F, H, hF, hH, hlip, heq⟩ := hw
    have rep (j : Fin J) : ∃ a : ↥S, actorClose (F j) a.val R n := by
      obtain ⟨g, hg, eq⟩ := cover _ (hF j)
      exact ⟨⟨g, hg⟩, eq⟩
    choose f hff using rep
    let F' : Fin J → D d := fun j => (f j).val
    obtain ⟨H', hH', appr⟩ := templates ⟨H, hH, hlip⟩
    refine ⟨(f, ⟨H', hH'⟩), ?_⟩
    intro k hk y hy
    obtain ⟨ha, he⟩ := hn hG F F' hF (fun j => controlled _ (f j).property) hff k hk y hy
    rw [heq k y]
    change |H (features G F k y) - H'.val (features G F' k y)| ≤ δ
    have left : |H (features G F k y) - H'.val (features G F k y)| ≤ δ / 2 := appr _ ha
    have right := (H'.property.2 _ _).trans ((le_div_iff₀' hc).mp he)
    exact (abs_sub_le _ (H'.val (features G F k y)) _).trans
      ((add_le_add left right).trans (by linarith))
  let Pairs := (↥S × M) × (↥S × M)
  let make (q : Pairs) : ProbeCfg G C J :=
    ⟨q.1.1.val, q.2.1.val, mask q.1.2, mask q.2.2,
      controlled _ q.1.1.property, controlled _ q.2.1.property, valid q.1.2, valid q.2.2⟩
  refine ⟨Finset.univ.image make, ?_, ?_⟩
  · refine (Nat.cast_le.mpr (Finset.card_image_le (s := Finset.univ) (f := make))).trans ?_
    simp only [Finset.card_univ, Pairs, M, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    have hw : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    exact pair_count J S.card T.card (one_le_pow₀ hw) hS
  intro p
  obtain ⟨g, hg, cg⟩ := cover _ p.cg
  obtain ⟨h, hh, ch⟩ := cover _ p.ch
  obtain ⟨w, cw⟩ := near _ p.cW
  obtain ⟨v, cv⟩ := near _ p.cV
  let z : Pairs := ((⟨g, hg⟩, w), (⟨h, hh⟩, v))
  exact ⟨make z, Finset.mem_image_of_mem make (Finset.mem_univ z), cg, ch, cw, cv⟩

end Peak.P
