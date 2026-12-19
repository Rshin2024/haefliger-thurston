import FactorRealImplementation

/-!
# Reduction of the uniform commutator estimate to the low frequencies

All geometric constants and the order threshold are chosen before the
scale. The only remaining input is the finite low-frequency substitute
and the three stated estimates on its residual.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

/-- Only the low-frequency construction, uniformly in the small scale.
The order-dependent costs may be enlarged later. -/
def LowFrequency (m : ℕ) : Prop :=
  ∃ s₀ : ℕ, ∀ s ≥ s₀, ∃ (d P : ℝ) (K L : ℕ → ℝ), 0 < d ∧ 0 < P ∧
    ∀ σ : Scale, σ.s = s → 1 ≤ σ.C → σ.δ ≤ d →
      ∃ w : Substitute μ σ (σ.δ^16/P) K L, w.first.length = m

variable {μ} {σ : Scale} {β : ℝ} {K L K' L' : ℕ → ℝ}

def Substitute.enlarge (w : Substitute μ σ β K L) (hk : K ≤ K') (hl : L ≤ L') :
    Substitute μ σ β K' L' where
  first := w.first
  raw := w.raw
  g := w.g
  smooth := w.smooth
  support := w.support
  blank := w.blank
  residual := {
    sharp := fun i h hh => (w.residual.sharp i h hh).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (hk i) (sq_nonneg _))) (apply_nonneg _ _))
    lower := fun i h hh => (w.residual.lower i h hh).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hk i) (sq_nonneg _))
        (apply_nonneg _ _))
    qualitative := w.residual.qualitative }
  eval := w.eval
  equation := w.equation
  fixed := w.fixed
  left i A h := (w.left i A h).trans (mul_le_mul_of_nonneg_right (hl i) (pow_nonneg σ.hd.le _))
  right i v h t ht := (w.right i v h t ht).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hl i) (apply_nonneg _ _))
      (pow_nonneg σ.hd.le _))

omit [μ.IsAddHaarMeasure] in
lemma target_small {s : ℕ} {V W : ℝ} (hV : 0 < V) (hW : 0 < W)
    (hs : 2*bottom I ≤ s)
    (h : ∀ y : Space I → Space I, ContDiff ℝ ∞ y →
      (∀ x ∉ closedBall (0:Space I) 1, y x = 0) → total μ s y ≤ V * orderNorm μ s y)
    {Y : Disk (Space I)} (hy : Y ∈ targets I) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hY : N μ s 0 Y ≤ 1/(W*V) * δ^17) :
    W * total μ (2*bottom I) (displacement Y) ≤ δ^2 := by
  have hi : WithinOne (displacement Y) := hy
  rw [N,Nat.add_zero] at hY
  apply (mul_le_mul_of_nonneg_left ((total_mono μ hs _).trans
    (h _ (displacement_smooth Y) hi.support)) hW.le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hV.le) hW.le).trans
  calc
    _ = δ^17 := by field_simp
    _ ≤ _ := pow_le_pow_of_le_one hd.le hd' (by decide)

variable [Nonempty I] {m : ℕ}

theorem available_of_low (a : Atlas (Space I)) (h : LowFrequency μ m) :
    ∃ u : Schedule, u.low = m ∧ u.patches = a.m ∧
      Module.finrank ℝ (Space I)+2 ≤ 2*u.s ∧
      Jets.Available u (q μ u.s) (N μ u.s) (targets I) := by
  obtain ⟨z⟩ := model_exists μ a
  obtain ⟨s₀,hlow⟩ := h
  let n := Module.finrank ℝ (Space I)
  obtain ⟨s,hs,h₃,large⟩ :=
    threshold_exists n (max s₀ (2*bottom I+2)) z.est.C
  have hs' : 2*bottom I + 1 < s := (le_max_right _ _).trans hs
  obtain ⟨d,P,K₀,L₀,hd,hP,hw⟩ := hlow s ((le_max_left _ _).trans hs)
  obtain ⟨V,hV,hv⟩ := total_to_order μ (isCompact_closedBall (0:Space I) 1) subset_rfl s
  let K := fun i => max (z.est.K (s+i)) (K₀ i)
  let L := fun i => max (z.left (s+i)) (max (z.suf.cost s i K) (L₀ i))
  have hk (i) : 1 ≤ K i := (z.est.hK _).trans (le_max_left _ _)
  have hl (i) : 1 ≤ L i := (z.hl _).trans (le_max_left _ _)
  have hW := zero_lt_one.trans_le z.est.hW
  have hW' := hW.trans_le z.he
  have hK := zero_lt_one.trans_le (hk 0)
  have hV' := zero_lt_one.trans_le hV
  let c := 1 / (z.est.W*V)
  let d₀ := min d (min z.d (P/(z.W*K 0)))
  have hd₀ : 0 < d₀ := lt_min hd (lt_min z.hd (by positivity))
  let u : Schedule := ⟨n,s,z.est.C,P,c,d₀,K,L,m,a.m,zero_le_one.trans z.est.hC,
    hP,by unfold c; positivity,hd₀,hk,hl,h₃,large s le_rfl⟩
  have hdim : Module.finrank ℝ (Space I)+2 ≤ 2*s := by
    rw [finrank_euclideanSpace]
    unfold bottom at hs'
    omega
  refine ⟨u,rfl,rfl,hdim,?_⟩
  intro σ hn hσ hc hδ
  change σ.n = n at hn
  change σ.s = s at hσ
  change σ.C = z.est.C at hc
  change σ.δ ≤ d₀ at hδ
  have hρ : σ.δ ≤ P/(z.W*K 0) :=
    hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : z.W*K 0*(σ.δ^16/P) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one hP,mul_comm]
    have hpow : σ.δ^16 ≤ σ.δ :=
      (pow_le_pow_of_le_one σ.hd.le σ.δ_one (by decide : 1 ≤ 16)).trans_eq (pow_one _)
    exact (le_div_iff₀ (by positivity : 0 < z.W*K 0)).mp (hpow.trans hρ)
  have ready : Ready z σ (σ.δ^16/P) K L := by
    refine ⟨hn,by rw [hσ]; exact hs',hc.ge,
      hδ.trans ((min_le_right _ _).trans (min_le_left _ _)),?_,?_,?_,hsmall,
      div_nonneg (pow_nonneg σ.hd.le _) hP.le⟩
    · intro i; rw [hσ]; exact le_max_left _ _
    · intro i; rw [hσ]; exact le_max_left _ _
    · intro i; rw [hσ]; exact (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨w,hm⟩ := hw σ hσ (z.est.hC.trans hc.ge) (hδ.trans (min_le_left _ _))
  let v := w.enlarge (K':=K) (L':=L) (fun _ => le_max_right _ _)
    (fun _ => (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨A,hA,ha⟩ := ready.complete v
  have heu : u.s = σ.s := hσ.symm
  rw [heu]
  refine ⟨v.first,A,hm,hA,?_⟩
  intro Y hy hY
  apply ha Y hy
  rw [hσ] at hY
  exact target_small hV' hW (by omega) hv hy σ.hd σ.δ_one hY

theorem estimate_of_low (a : Atlas (Space I)) (h : LowFrequency μ m) :
    Nonempty (Rapid.Estimate (Space I) 1 (m+2*a.m)) := by
  obtain ⟨u,hl,hp,hs,H⟩ := available_of_low a h
  simpa only [hl,hp] using rapid_estimate μ u hs H

theorem estimate_exists_of_low (h : LowFrequency μ m) :
    ∃ J : ℕ, Nonempty (Rapid.Estimate (Space I) 1 J) := by
  obtain ⟨a⟩ := has_atlas (Space I)
  exact ⟨_,estimate_of_low a h⟩

end HaefligerThurston.Factor.Concrete
