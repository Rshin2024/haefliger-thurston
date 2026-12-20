import Orbit.VHighEstimate
import Orbit.VTruncDef
import Orbit.VRow

/-! Convergence of a high row against vectors supported in the allowed column set. -/
noncomputable section
namespace HTOrbit.V
open Filter
open scoped Topology

theorem high_limit {G J : Type} [Group G] [Countable G] [Countable J]
    {s : Space G} {K : J → s.X → G → ℝ} (h : Rows s K)
    {S : Set s.X} {E : J → Set s.X} (b : Trunc s K S E) (x : s.X)
    (w : ℕ → H (s.O x)) (hw : ∀ m, ‖w m‖ ≤ 1)
    (hs : ∀ m a, s.T a.val x ∉ S → w m a = 0)
    (hb : Tendsto (fun m => ‖b.B m x (w m)‖) atTop (𝓝 0))
    (j : J) (a : s.O x) (ha : s.T a.val x ∈ E j) :
    Tendsto (fun m => inner ℝ (h.row j x a) (w m)) atTop (𝓝 0) := by
  refine high_limit_aux (h.row j x a) (fun m => b.B m x) (j, a)
    (fun c => s.T c.val x ∈ S) ?_ ?_ (fun m c => b.col m x c) w hw hs hb
  · intro c hc
    rw [h.row_apply]
    exact b.lim x j a c ha hc
  · intro m c
    rw [h.row_apply]
    exact b.abs m x j a c

end HTOrbit.V
