import FirstOrder.SValue
import TransportCore.AssemblyTrace
import FirstOrder.LCompare

/-! Move each selected node to its successor under the actor of that color. -/
noncomputable section
namespace HTFirst.S
open FiniteOrderTools.Assembly

variable {n p : ℕ} {I D : Type} {Q : I × D → ℝ}
variable (t : Track n I D Q)

private theorem Track.pick_some_iff (S : Set ((I × D) × ℕ)) (i : I) (d : D)
    (j : ℕ) (u : I × D) :
    t.pick S (i,d,j) = some u ↔ j ≤ t.len (i,d) ∧ ((i,d),j) ∈ S ∧ (i,d) = u := by
  classical
  simp [Track.pick, and_assoc]

private theorem Track.pick_size (hQ : ∀ s, 1 ≤ Q s) (S : Set ((I × D) × ℕ)) :
    ∀ i a u, t.pick S (i,a) = some u → Q u ≤ (t.place hQ).P (i,a) := by
  rintro i ⟨d,j⟩ u h
  obtain ⟨_, _, rfl⟩ := (t.pick_some_iff S i d j u).mp h
  exact le_rfl

/-- The end-node mask reads the color of the preceding step. Both placements
retain the original slot, so the motion uses exactly its fitted radius. -/
theorem Track.move_match (hQ : ∀ s, 1 ≤ Q s) {K : Type}
    (color : (I × D) × ℕ → K) (act : K → Local.Actor n I)
    (hm : Moves t color act) (k : K) :
    Local.Match (act k) (t.place hQ) (t.place hQ)
      (t.pick (Route.start t.len ∩ fiber color k))
      (t.pick (Route.finish t.len ∩ fiber (Route.prev color) k)) Q where
  size := t.pick_size hQ _
  size' := t.pick_size hQ _
  forward := by
    rintro i ⟨d,j⟩ u _ h
    obtain ⟨_, ⟨hj, hc⟩, rfl⟩ := (t.pick_some_iff _ i d j u).mp h
    change j < t.len (i,d) at hj
    change color ((i,d),j) = k at hc
    refine ⟨(d,j+1), Nat.succ_le_of_lt hj, ?_, ?_⟩
    · exact (t.pick_some_iff _ i d (j+1) _).mpr
        ⟨Nat.succ_le_of_lt hj, ⟨⟨Nat.succ_pos j, Nat.succ_le_of_lt hj⟩, hc⟩, rfl⟩
    · intro y hy
      have hmove := hm (i,d) j hj y hy
      rw [hc] at hmove
      exact hmove
  backward := by
    rintro i ⟨d,j⟩ u _ h
    obtain ⟨_, ⟨⟨hp, hj⟩, hc⟩, rfl⟩ := (t.pick_some_iff _ i d j u).mp h
    cases j with
    | zero => exact (Nat.lt_irrefl 0 hp).elim
    | succ j =>
      change j + 1 ≤ t.len (i,d) at hj
      change color ((i,d),j) = k at hc
      have hlt : j < t.len (i,d) := Nat.lt_of_succ_le hj
      refine ⟨(d,j), hlt.le, ?_, ?_⟩
      · exact (t.pick_some_iff _ i d j _).mpr ⟨hlt.le, ⟨hlt, hc⟩, rfl⟩
      · intro y hy
        have hmove := hm (i,d) j hlt y hy
        rw [hc] at hmove
        exact hmove

/-- The two families at the ends of all steps of one color have equal values. -/
theorem Track.move_value (X0 : Input n p I D Q) {K : Type}
    (color : (I × D) × ℕ → K) (act : K → Local.Actor n I)
    (hm : Moves t color act) (k : K) :
    t.value X0 (Route.start t.len ∩ fiber color k) =
      t.value X0 (Route.finish t.len ∩ fiber (Route.prev color) k) := by
  symm
  apply (val_eq _ _).mpr
  exact (t.move_match X0.hQ color act hm k).compare (t.pick_fin _) (t.pick_fin _)
    (p := p) ⟨X0.z, X0.cyc⟩ X0.fit

end HTFirst.S
