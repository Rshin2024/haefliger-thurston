import Gap.Targets
import Gap.MBase
import Gap.FPairs
import Gap.FBoxes
import Gap.FSelect
import Gap.FColumn

/-! # A positive proportion of distinct integral letters in one real chart -/
noncomputable section
namespace Gap

private theorem normalized_det_one {p : ℕ} {X : Mat ℤ}
    (hp : 0 < p) (h : X.det = p) :
    (X.normalize (Real.sqrt p)).det = 1 := by
  rw [Mat.det_normalize, h, Int.cast_natCast, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact div_self (by exact_mod_cast hp.ne')

/-- The positive fraction depends only on the prescribed neighborhood. -/
theorem letters_exists {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ p : ℕ, p.Prime → 64 ≤ p →
      ∃ k : ℕ, c * p ≤ (k:ℝ) ∧ ∃ M : Fin k → Mat ℤ, Letters p M δ := by
  obtain ⟨m,hm,color,hnear⟩ := F.boxes hd
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hden : 1 ≤ 32 * (m:ℝ) := by linarith
  refine ⟨1 / (32*(m:ℝ)), by positivity, one_div_le_one_div_of_le zero_lt_one hden |>.trans
    (by norm_num), ?_⟩
  intro p hp hp64
  obtain ⟨hs,hlo,hhi⟩ := F.prime_size hp64
  obtain ⟨T,hsize,hcol⟩ := F.pairs (Nat.sqrt p) hs
  have pick (q : T) : ∃ X : Mat ℤ,
      X.a = q.val.1 ∧ X.c = q.val.2 ∧ X.det = p ∧
      (X.normalize (Real.sqrt p)).Bound 64 := by
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hcol q.val q.property
    exact F.column hs hlo hhi h1 h2 h3 h4 h5 h6

  let M : T → Mat ℤ := fun q => (pick q).choose
  have spec (q : T) : (M q).a = q.val.1 ∧ (M q).c = q.val.2 ∧ (M q).det = p ∧
      ((M q).normalize (Real.sqrt p)).Bound 64 := (pick q).choose_spec
  have inj : Function.Injective M := by
    intro q u e
    refine Subtype.ext (Prod.ext ?_ ?_)
    · apply Int.ofNat_inj.mp
      rw [← (spec q).1, ← (spec u).1, e]
    · apply Int.ofNat_inj.mp
      rw [← (spec q).2.1, ← (spec u).2.1, e]
  obtain ⟨k,hk,e,hc⟩ := F.select m (fun q => color ((M q).normalize (Real.sqrt p))) hm
  have he : T.card ≤ m*k := by simpa only [Fintype.card_coe] using hk
  have hpair (i j : Fin k) := hnear _ _ (spec (e i)).2.2.2 (spec (e j)).2.2.2
    (normalized_det_one hp.pos (spec (e i)).2.2.1)
    (normalized_det_one hp.pos (spec (e j)).2.2.1) (hc i j)
  refine ⟨k, F.card_low hm hhi hsize he, M ∘ e, hp,
    fun i => (spec (e i)).2.2.1, inj.comp e.injective, ?_, ?_⟩
  · intro i j
    have h := (hpair i j).1
    rw [Mat.adj_normalize, ← Mat.normalize_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
    exact h
  · intro i j
    have h := (hpair i j).2
    rw [Mat.adj_normalize, ← Mat.normalize_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
    exact h

#print axioms letters_exists
end Gap

