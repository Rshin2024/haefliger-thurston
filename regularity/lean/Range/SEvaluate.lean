import Range.SIntegrate
import Range.SRoot
import Range.RResult

/-! # The finite boundary detects the prepared initial cycle -/
noncomputable section
namespace HTRange.S.Bundle
open FiniteOrderTools.Placement.Linear

variable {p n d B : ℕ} {g : Grid p n d B} {M : Marks}
    {z : Seeds n (d+1) p M} (b : Bundle g z)

theorem initial_kept {hg : g.Good} {hB : 0 < B} (A : Masks hg hB) (hb : 2 ≤ B) :
    ∃ j : A.ι (stair_shape p B hb).val,
      ((A.P (stair_shape p B hb).val).keep (d+1) M {j}).linear (b.initial hg hb) =
        b.initial hg hb := by
  let s := (stair_shape p B hb).val
  obtain ⟨j,hj⟩ := root_part (stair_mem p B hb) (A.realized s)
    (A.region s _ (sTests_root g s))
  refine ⟨j,?_⟩
  rw [Partition.keep_region _ _ _ _ (root_split hg s)
    (((A.P s).region_singleton j).trans hj)]
  exact keep_nested (root_split hg s) (root_split hg s) Set.Subset.rfl (b.label _)

/-- After restricting to the unique lower slot, the chain bounds in the global model. -/
theorem initial_bound (hg : g.Good) (hp : 0 < p) (hb : 2 ≤ B) (hn : p < n)
    (low : Lower n (d+1) p) (hz : Moore (Y n (d+1) M Set.univ) z) :
    (zIncl n (d+1) M (Set.subset_univ _)).linear (b.initial hg hb) ∈
      (Z n (d+1) M Set.univ).complex.bounds p := by

  have hB : 0 < B := by omega
  let A := masks hg hB
  obtain ⟨V,hV⟩ := R.descent (Nat.succ_pos d) hB (g.arrowData hB hg) A M hn low
  obtain ⟨j,hj⟩ := b.initial_kept A hb
  have he := hV (stair_shape p B hb).val j (b.initial_grade hg hb) hj
  exact Eq.mp (congrArg (fun x => x ∈ (Z n (d+1) M Set.univ).complex.bounds p) he)
    (b.bounded_point A V hp hb hz)

include b in
theorem projected_bound (hg : g.Good) (hp : 0 < p) (hb : 2 ≤ B) (hn : p < n)
    (low : Lower n (d+1) p) (hz : Moore (Y n (d+1) M Set.univ) z)
    {C : ℝ} (hc : ∀ x ∈ z.support, Good C x) :
    (q n (d+1) M Set.univ).linear
      ((Y n (d+1) M Set.univ).clean ((Y n (d+1) M Set.univ).insert p z)) ∈
      (Z n (d+1) M Set.univ).complex.bounds p :=
  root_reflect_all b hg (stair_shape p B hb) (stair_mem p B hb) (stair_shape_V p B hb)
    hc (b.initial_bound hg hp hb hn low hz)

end HTRange.S.Bundle
