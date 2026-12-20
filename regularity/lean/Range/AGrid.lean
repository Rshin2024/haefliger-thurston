import Range.AContract
import Range.AScales
import Range.APhase
import Range.AVector
import Range.ASeparation
import Range.ALayer
import Range.ACover
import Range.AMove
import Range.ATop
import Range.AJoin

/-! # Simultaneous separated charts in the strict range

Every admitted selector has disjoint compact sides. All legal right joins
and their reverses agree with ambient maps of the prescribed finite order
on the entire slots. -/
namespace HTRange
open A

theorem A.Digits.good {p n d B L J : ℕ} {s : Params p n d B L J} (V : Digits s) :
    V.grid.Good := by
  have lay := V.separated.layer
  exact ⟨fun ha hb hne => V.slot_sep ha hb hne,
    compact_of_layer lay, cover_of_layer lay, split_of_layer s.hB lay,
    maps_join s.hB (V.maps_up lay) (V.maps_inc lay)⟩

theorem grid_exists {p n d : ℕ} (hp : 0 < p) (hd : 0 < d) (hn : p*d < n) :
    ∃ B : ℕ, 2 ≤ B ∧ ∃ g : Grid p n d B, g.Good := by
  obtain ⟨B,L,J,⟨s⟩⟩ := params_exists hp hd hn
  obtain ⟨P⟩ := path_exists s.hd s.hL s.hJ s.size
  obtain ⟨V⟩ := digits_exists s P
  exact ⟨B,(by omega : 2 ≤ 4).trans s.hB,V.grid,V.good⟩

end HTRange
