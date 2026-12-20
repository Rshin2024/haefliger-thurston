import Range.SEvaluate
import Range.SMake
import Range.CPrepare
import Range.QPlace
import Range.AGrid

/-! # The geometric projection theorem in the strict range -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear

/-- In the strict range every absolute marked cycle dies after forgetting
the base away from the active regions. -/
theorem geom_kill {n r p : ℕ} (hr : 2 ≤ r) (hp : 0 < p) (hn : p * (r-1) < n)
    (low : Lower n r p) (M : Marks) [Nonempty M.B] : Kill n r p M := by
  obtain _|d := r
  · omega
  have hd : 0 < d := by omega
  have hdn : p*d < n := hn
  have hpn : p < n := (Nat.le_mul_of_pos_right p hd).trans_lt hdn
  obtain ⟨B,hB,g,hg⟩ := grid_exists hp hd hdn
  intro x hx
  obtain ⟨C,_,z,hz,hc,he⟩ := prepare hr hp (M := M) (n := n) ⟨x,hx⟩
  obtain ⟨b⟩ := S.bundle_exists (simultaneous (Nat.succ_pos d) hB) g hg hB z hc
  have hpz := b.projected_bound hg hp hB hpn low hz hc
  let Y' := Y n (d+1) M Set.univ
  let F := q n (d+1) M Set.univ
  let H := (Z n (d+1) M Set.univ).complex.bounds p
  have hdiff : F.linear (Y'.clean (Y'.insert p z) - x) ∈ H := F.chain.onBounds p he
  rw [map_sub] at hdiff
  have h := H.sub_mem hpz hdiff
  rwa [sub_sub_cancel] at h

#print axioms geom_kill

end HTRange

