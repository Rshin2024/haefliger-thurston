import Range.SRootDef
import Range.SBottom
import Range.CData
import Range.LData

/-! Undoing the similarity on the slot retained by the initial mask. -/
noncomputable section
namespace HTRange.S
open FiniteTransport Metric FiniteOrderTools.Placement.Linear

variable {n r p B : ℕ} {M : Marks} {C : ℝ} {g : Grid p n (r-1) B} {z : Seeds n r p M}

private lemma root_rad (g : Grid p n (r-1) B) : 0 < g.rad 0 :=
  pow_pos g.pos _

private def inverseRoot (g : Grid p n (r-1) B) (x : E n) : E n :=
  (g.rad 0)⁻¹ • (x - g.center 0)

private lemma inverse_root_chart (g : Grid p n (r-1) B) (x : E n) :
    inverseRoot g (g.chart 0 x) = x := by
  rw [inverseRoot, Grid.chart, add_sub_cancel_left, inv_smul_smul₀ (root_rad g).ne']

/-- The similarity of the initial ball is invertible on the whole ambient space. -/
def rootEquiv (g : Grid p n (r-1) B) :
    OpenEquiv r (Set.univ : Set (E n)) Set.univ where
  f := inverseRoot g
  g := g.chart 0
  source := isOpen_univ
  target := isOpen_univ
  left := by
    intro x _
    rw [Grid.chart, inverseRoot, smul_inv_smul₀ (root_rad g).ne', add_sub_cancel]
  right := fun x _ => inverse_root_chart g x
  into := fun _ _ => Set.mem_univ _
  back := fun _ _ => Set.mem_univ _
  reg := by
    have hi : ContDiff ℝ r (fun x : E n => x) := contDiff_id
    have hc : ContDiff ℝ r (fun _ : E n => g.center 0) := contDiff_const
    exact ((hi.sub hc).const_smul (g.rad 0)⁻¹).contDiffOn
  invreg := by
    have hi : ContDiff ℝ r (fun x : E n => x) := contDiff_id
    have hc : ContDiff ℝ r (fun _ : E n => g.center 0) := contDiff_const
    exact (hc.add (hi.const_smul (g.rad 0))).contDiffOn

private lemma root_mem (g : Grid p n (r-1) B) (s : Shape p B)
    (h : (0 : Addr p) ∈ s.slots) (x : E n) :
    g.chart 0 x ∈ g.K (s.slots ∩ {0}) ↔ ‖x‖ ≤ 1 := by
  rw [root_slot g h, Grid.slot, mem_closedBall, Grid.chart, dist_eq_norm,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (root_rad g).le]
  constructor
  · intro hx
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hx) (root_rad g)
  · exact mul_le_of_le_one_right (root_rad g).le

private theorem root_read (t : Cell p B p) (ht : t.V = stair p)
    (x : YObj n r M Set.univ p) : readAt B t.V x 0 = x := by
  rw [readAt_corner B t.V x 0 id]
  · exact x.pull_id
  intro j
  rw [zero_join, ht]
  exact point_stair B j

private theorem root_recoversX (hg : g.Good) (t : Cell p B p)
    (h : (0 : Addr p) ∈ t.val.slots)
    {x y : XObj n r Set.univ p} {u : XObj n r (g.K t.val.slots) p}
    (hx : GoodX C x)
    (hc : ∀ s a, ‖a‖ ≤ 1 → u.val.val s (g.chart 0 a) = g.chart 0 (x.val.val s a))
    (hy : Local.Sends (rootEquiv g).f
      (((u.restrict (root_split hg t.val)).incl (root_split hg t.val).sub).incl
        (Set.subset_univ _)) y) : y = x := by
  apply XObj.ext
  intro s
  apply Equiv.ext
  intro a
  have eq := hy.onSet s (g.chart 0 a) (Set.mem_univ _)
  change y.val.val s (inverseRoot g (g.chart 0 a)) = inverseRoot g
    ((u.restrict (root_split hg t.val)).val.val s (g.chart 0 a)) at eq
  rw [inverse_root_chart] at eq
  rw [eq]
  by_cases ha : ‖a‖ ≤ 1
  · rw [XObj.restrict_in _ _ s ((root_mem g t.val h a).mpr ha),
      hc s a ha, inverse_root_chart]
  · rw [XObj.restrict_out _ _ s ((root_mem g t.val h a).not.mpr ha), inverse_root_chart]
    exact (hx.support s a (by simpa [mem_closedBall] using ha)).symm

/-- Any representative transported by the inverse root map is the original marked plot. -/
theorem root_recovers (b : Bundle g z) (hg : g.Good) (t : Cell p B p)
    (h : (0 : Addr p) ∈ t.val.slots) (ht : t.V = stair p)
    (x : z.support) (hx : Good C x.val)
    (y : YObj n r M Set.univ p)
    (hy : Local.Pushes (rootEquiv g).f
      ((((b.u t x).restrict (root_split hg t.val)).incl (root_split hg t.val).sub).incl
        (Set.subset_univ _)) y) : y = x.val := by
  have hc := b.places t x
  apply YObj.ext
  · refine root_recoversX hg t h hx.base ?_ hy.base
    intro s a ha
    have hw := hc.base.chart ⟨0,h⟩ s a ha
    erw [root_read t ht x.val] at hw
    exact hw
  · intro i l
    refine root_recoversX hg t h (hx.entry i l) ?_ (hy.entry i l)
    intro s a ha
    have hw := (hc.entry i l).chart ⟨0,h⟩ s a ha
    erw [root_read t ht x.val] at hw
    exact hw

end HTRange.S
