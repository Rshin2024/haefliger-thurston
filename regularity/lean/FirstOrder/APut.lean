import FirstOrder.APutFit
import FirstOrder.AChainDef

/-! Packing retained columns agrees with packing after extension by idle
columns. The unused slots may themselves be active in the larger layout. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n k : ℕ} {I D T : Type}

/-- An omitted active ball misses every retained active ball and carries
the identity transport under extension by idle rows. -/
theorem packs_put_iff (L : Place n I T) (e : D ↪ T) (x : Arr n (I × D) k)
    (y : Arr n I k) :
    Packs L ((put n I e).f x) y ↔ Packs (L.restrict e) x y := by
  constructor
  · intro h
    constructor
    · intro i d ha a b v hv
      have hu := h.onBall i (e d) ha a b v hv
      rw [put_apply] at hu
      exact hu
    · intro i a b v hv
      by_cases ht : ∃ t, L.active i t ∧ v ∈ L.ball i t
      · obtain ⟨t, ha, hb⟩ := ht
        have hout : t ∉ Set.range e := by
          rintro ⟨d,rfl⟩
          exact hv d ha hb
        rw [h.onBall i t ha a b v hb, put_out e x i t hout]
        exact (L.chart i t).apply_symm_apply v
      · exact h.off i a b v fun t ha hb => ht ⟨t,ha,hb⟩
  · intro h
    constructor
    · intro i t ha a b v hv
      by_cases ht : t ∈ Set.range e
      · obtain ⟨d,rfl⟩ := ht
        rw [put_apply]
        exact h.onBall i d ha a b v hv
      · have ho : ∀ d, (L.restrict e).active i d → v ∉ (L.restrict e).ball i d := by
          intro d hd hb
          have hne : e d ≠ t := fun he => ht ⟨d, he⟩
          exact Set.disjoint_left.mp (L.sep i hne hd ha) hb hv
        rw [h.off i a b v ho, put_out e x i t ht]
        exact ((L.chart i t).apply_symm_apply v).symm
    · intro i a b v hv
      exact h.off i a b v fun d => hv (e d)

/-- Even when no packed transport exists, both definitions select the same base. -/
theorem packed_put (L : Place n I T) (e : D ↪ T) (x : Arr n (I × D) k) :
    packed L ((put n I e).f x) = packed (L.restrict e) x := by
  have he : (∃ y, Packs L ((put n I e).f x) y) ↔
      ∃ y, Packs (L.restrict e) x y := exists_congr (packs_put_iff L e x)
  by_cases h : ∃ y, Packs L ((put n I e).f x) y
  · exact ((packs_put_iff L e x _).mp (packed_spec h)).unique (packed_spec (he.mp h))
  · simp only [packed, dite_eq_right h, dite_eq_right (mt he.mpr h)]

theorem pack_put (L : Place n I T) (e : D ↪ T) {z : (X n (I × D)).A}
    (hf : z ∈ Fits (n := n) (L.restrict e).P) :
    pack L ((put n I e).linear z) = pack (L.restrict e) z := by
  apply fits_eq (f := (pack L).comp (put n I e).linear) (g := pack (L.restrict e)) hf
  intro k x _
  rw [AddMonoidHom.comp_apply, (put n I e).linear_gen (n := k) x,
    pack_gen L (k := k) ((put n I e).f x), pack_gen (L.restrict e) x, packed_put]

end HTFirst.A
