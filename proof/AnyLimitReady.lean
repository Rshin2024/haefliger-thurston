import AnyLimitGrowth

/-!
# Choosing the invariant order and the initial admissible family

Only the constants for one high order enter the seed cap. Every other
order is then handled off a finite set of stages and initial indices.
-/

noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric Filter
open HaefligerThurston

variable {μ : Measure (HaefligerThurston.DimSpace dim)} {m : ℕ} {g : (HaefligerThurston.DimGroup dim)} {n i k p B : ℕ} {C s t : ℝ}


namespace Program
variable [μ.IsAddHaarMeasure] (P : Program μ m)

theorem initial (q : Rapid.Initial (HaefligerThurston.DimSpace dim) m) :
    ∃ (R : ℕ) (u : ℕ → ℝ) (v : ℕ → Word (HaefligerThurston.DimGroup dim)), P.Ready u R ∧
      Rows.InitialRows q v ∧ (∀ r, ∃ K, ∀ ν, RowRate.height μ r (v ν) ≤ K) ∧
      ∀ ν, P.Good u R (ν,0) (v ν) := by
  obtain ⟨R,hR,hcore,d,hd,cut⟩ := bridge μ P.L 24 (P.P+3) P.floor
    (show 1 ≤ (1:ℝ) from le_rfl)
  have hD := zero_lt_one.trans_le P.Dge
  have hK := zero_lt_one.trans_le (P.double_price R)
  let c := min (min d (P.cutoff R)) (min P.D⁻¹ (2*P.price R)⁻¹)
  have hc : 0 < c := lt_min (lt_min hd (P.rates R).2)
    (lt_min (inv_pos.mpr hD) (inv_pos.mpr hK))
  obtain ⟨u,v,b,hcap,init,sm,all,first⟩ := initial_height μ q R hc
    (by decide : (32:ℕ) ≠ 0)
  have cap (ν : ℕ) : (u ν ≤ d ∧ u ν ≤ P.cutoff R) ∧
      (u ν ≤ P.D⁻¹ ∧ u ν ≤ (2*P.price R)⁻¹) := by
    simpa only [c,le_min_iff] using hcap ν
  have e : ∀ ν, u ν * P.D ≤ 1 := fun ν =>
    (mul_le_mul_of_nonneg_right (cap ν).2.1 hD.le).trans (inv_mul_cancel₀ hD.ne').le
  have f : ∀ ν, u ν * (2*P.price R) ≤ 1 := fun ν =>
    (mul_le_mul_of_nonneg_right (cap ν).2.2 hK.le).trans (inv_mul_cancel₀ hK.ne').le
  refine ⟨R,u,v,⟨b,hR,b.uniform_absorb P.Dge e,b.uniform_absorb (P.double_price R) f,
    fun z => (b.upper z).trans (cap z.1).1.2,?_⟩,init,all,?_⟩
  · intro z g hg hi
    refine ⟨hg.1,cut _ (b.positive z) (b.le_one z)
      ((b.upper z).trans (cap z.1).1.1) g (hg.1.enlarge (stageRadius z.2).property.2) ?_ hi⟩
    rw [one_mul]
    exact hg.2.trans (pow_le_pow_of_le_one (b.positive _).le (b.le_one _) (by decide))
  · intro ν
    refine ⟨init.1 ν,init.2.1 ν,?_,?_⟩
    · have member (g : (HaefligerThurston.DimGroup dim)) (hg : Inside g.val 1 ∧ Rapid.gauge g R ≤ u ν^32) :
          Principal 0 (sigma u (ν,0)) g := by
        rw [Principal,radius_zero,sigma_zero]
        exact ⟨hg.1,(Rapid.gauge_mono _ hcore).trans hg.2⟩
      intro p hp
      exact ⟨member _ (sm ν p hp).1,member _ (sm ν p hp).2⟩
    · rw [sigma_zero]
      exact first _ (by omega) ν

variable {P} {u : ℕ → ℝ} {R : ℕ}

lemma Ready.late (h : P.Ready u R) (n : ℕ) :
    ∃ r ≥ P.floor, ∀ᶠ z in cofinite, sigma u z ≤ P.cutoff r ∧
      ∀ (g : (HaefligerThurston.DimGroup dim)) (Y : ℝ), Inside g.val 2 → Rapid.gauge g (coreDim dim) ≤ P.C*(sigma u z)^2 →
        Y ≤ (sigma u z)⁻¹^(P.P+3) →
        sob μ r g ≤ P.price r^(z.2+1)*(sigma u z)⁻¹^P.P*Y →
        Rapid.gauge g n ≤ sigma u z := by
  obtain ⟨r,hr,_,d,hd,interp⟩ :=
    bridge μ n 1 (P.P+1+(P.P+3)) P.floor P.Cge
  refine ⟨r,hr,?_⟩
  filter_upwards [h.seed.little hd,h.seed.little (P.rates r).2,
    h.seed.cost_eventually (P.rates r).1] with z hσ hcut hcost
  refine ⟨hcut,?_⟩
  intro g Y hg lo hy hi
  have hx := auxiliary_cost (h.seed.positive z) hcost (P.rates r).1 hy
  simpa only [pow_one] using
    interp _ (h.seed.positive z) (h.seed.le_one z) hσ g hg lo (hi.trans hx)

end Program
end HaefligerThurston.Dimension
