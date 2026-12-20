import Range.APhaseTrip
import Mathlib.Data.Fintype.EquivFin

/-! Finite lattice with a spare site above the shared coordinate. -/
noncomputable section
namespace HTRange.A.Phase

structure Sites (d B L J : ℕ) where
  v : ℕ → Site d
  start : v 0 = 0
  distinct : ∀ {i j : ℕ}, i ≤ B → j ≤ B → i ≠ j → v i ≠ v j
  priv : ∀ i l, (v i).1 l ≤ L
  shared : ∀ i, (v i).2 ≤ J

variable {d B L J : ℕ}

private def lattice (a : (Fin d → Fin L) × Fin J) : Site d :=
  (fun j => (a.1 j).val, a.2.val)

private lemma lattice_injective :
    Function.Injective (lattice (d := d) (L := L) (J := J)) := by
  intro a b h
  apply Prod.ext
  · funext i
    exact Fin.ext (congrArg (fun z : Site d => z.1 i) h)
  · exact Fin.ext (congrArg Prod.snd h)

private lemma not_spare (a : (Fin d → Fin L) × Fin J) : lattice a ≠ (0,J) := by
  intro h
  exact a.2.isLt.ne (congrArg Prod.snd h)

lemma sites_exist (hL : 2 ≤ L) (hJ : 2 ≤ J) (hB : B = L^d * J) :
    Nonempty (Sites d B L J) := by
  classical
  have hL0 : 0 < L := by omega
  have hJ0 : 0 < J := by omega
  have hB0 : 0 < B := by rw [hB]; positivity
  let z : (Fin d → Fin L) × Fin J := (fun _ => ⟨0,hL0⟩, ⟨0,hJ0⟩)
  let f : Fin B ≃ (Fin d → Fin L) × Fin J :=
    Fintype.equivOfCardEq (by simp [hB])
  let e := f.trans (Equiv.swap (f ⟨0,hB0⟩) z)
  let v (i : ℕ) : Site d := if h : i < B then lattice (e ⟨i,h⟩) else (0,J)
  refine ⟨⟨v,?_,?_,?_,?_⟩⟩
  · unfold v
    rw [dite_eq_left hB0]
    change lattice (Equiv.swap _ _ _) = _
    rw [Equiv.swap_apply_left]
    rfl
  · intro i j hi hj hne
    by_cases h : i < B
    · by_cases h' : j < B
      · simp only [v, dite_eq_left h, dite_eq_left h']
        intro he
        exact hne (congrArg Fin.val (e.injective (lattice_injective he)))
      · simp only [v, dite_eq_left h, dite_eq_right h']
        exact not_spare _
    · have h' : j < B := by omega
      simp only [v, dite_eq_right h, dite_eq_left h']
      exact (not_spare _).symm
  · intro i l
    unfold v
    split
    · exact (e _ |>.1 l).isLt.le
    · exact Nat.zero_le _
  · intro i
    unfold v
    split
    · exact (e _).2.isLt.le
    · exact le_rfl

end HTRange.A.Phase
