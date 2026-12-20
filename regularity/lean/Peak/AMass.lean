import Peak.AMetric

/-! Positive limiting weights for a finite test. -/
noncomputable section
namespace Peak.A
open Filter
open scoped Topology

theorem asym_le {x y : ℕ → ℝ} {a b : ℝ} (h : Asym x y) (hx : Tendsto x uf (𝓝 a))
    (hy : Tendsto y uf (𝓝 b)) : a ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε he
  exact le_of_tendsto_of_tendsto hx (hy.add_const ε)
    ((h ε he).filter_mono Nat.hyperfilter_le_atTop)

variable {d : Shape} {ι L : Type} [Fintype ι] [Fintype L]
  {P : Packet d ι L} {f : Fin d.p → Maps d} {A : ι → Maps d} {e : ι} {m C : ℝ}

theorem mass_lim (h : TestOK f A e m C P) (l : L) :
    Tendsto (P.μ l) uf (𝓝 (mass P l)) := by
  obtain ⟨b, hb⟩ := h.bound l
  have hn : Set.Icc 0 b ∈ (hyperfilter ℕ).map (P.μ l) := by
    rw [Ultrafilter.mem_map]
    exact Eventually.of_forall fun n => ⟨h.nonneg l n, hb n⟩
  obtain ⟨a, _, ha⟩ := (isCompact_Icc (a := (0:ℝ)) (b := b)).ultrafilter_le_nhds' _ hn
  exact tendsto_nhds_limUnder ⟨a, ha⟩

theorem mass_nonneg (h : TestOK f A e m C P) (l : L) : 0 ≤ mass P l :=
  ge_of_tendsto' (mass_lim h l) (h.nonneg l)

theorem mass_lower (h : TestOK f A e m C P) : m ≤ ∑ l, mass P l :=
  ge_of_tendsto (tendsto_finsetSum _ (fun l _ => mass_lim h l))
    (h.mass.filter_mono Nat.hyperfilter_le_atTop)

theorem cost_nonneg (h : TestOK f A e m C P) (l : L) (g : Maps d) (i : Fin d.p) :
    0 ≤ cost P l g i := by
  unfold cost
  apply Finset.sum_nonneg
  intro a _
  split
  · exact mul_nonneg (pow_nonneg (h.pos l a).le _) (sq_nonneg _)
  · exact le_rfl

end Peak.A
