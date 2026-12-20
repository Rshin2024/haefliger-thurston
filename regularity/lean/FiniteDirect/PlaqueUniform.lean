import FiniteDirect.Order
import FiniteDirect.PlaqueBasic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A common radius for local transport

We take a metric neighborhood of the compact diagonal over a closed
support ball. The same radius then works over the whole fiber since
all transports are the identity outside that ball.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff
variable {k n : ℕ} {T U : Data n k} {r : ℝ}

/-- The same ambient extension works throughout the interior of its
domain, including at points of the simplex boundary. -/
lemma Regular.eventually {a b : Δ k} {x : E n} (h : Regular T a b x) :
    ∀ᶠ p : Δ k × Δ k × E n in 𝓝 (a, b, x), Regular T p.1 p.2.1 p.2.2 := by
  obtain ⟨V, hV, G, hG, e⟩ := h
  let j : Δ k × Δ k × E n → Parameters k × Parameters k × E n :=
    fun p => (p.1.val, p.2.1.val, p.2.2)
  have hj : Continuous j := by fun_prop
  have hi : j (a, b, x) ∈ interior V := mem_interior_iff_mem_nhds.mpr hV
  filter_upwards [hj.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi)] with p hp
  exact ⟨V, mem_interior_iff_mem_nhds.mp hp, G, hG, e⟩

/-- Fixing the endpoints in an ambient extension gives the spatial germ. -/
lemma Regular.spatial {a b : Δ k} {x : E n} (h : Regular T a b x) :
    ContDiffAt ℝ FiniteDirect.order (T a b) x := by
  obtain ⟨V, hV, G, hG, e⟩ := h
  let j : E n → Parameters k × Parameters k × E n := fun y => (a.val, b.val, y)
  have hj : ContDiff ℝ FiniteDirect.order j := contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hg : ContDiffAt ℝ FiniteDirect.order G (j x) := hG.contDiffAt hV
  apply (hg.comp x hj.contDiffAt).congr_of_eventuallyEq
  filter_upwards [hj.continuous.continuousAt.preimage_mem_nhds hV] with y hy
  exact (e a b y hy).symm

omit [FiniteDirect.Regularity] in
lemma near_agree (hr : 0 < r) (h : Near T U r) : Agree T U := by
  intro a x
  have hd : Continuous (fun p : Δ k × Δ k × E n => dist p.1 p.2.1) := by fun_prop
  have h0 : dist a a < r := by rwa [dist_self]
  filter_upwards [(isOpen_lt hd continuous_const).mem_nhds
    (show (a, a, x) ∈ {p : Δ k × Δ k × E n | dist p.1 p.2.1 < r} from h0)] with p hp
  exact congrFun (h _ _ hp) _

/-- Restrict the ambient extension to a small enough ball to preserve
the asserted equality after changing the transport representative. -/
lemma regular_agree (h : Agree T U) (a : Δ k) (x : E n) (ht : Regular T a a x) :
    Regular U a a x := by
  obtain ⟨V, hV, G, hG, e⟩ := ht
  obtain ⟨d, hd, he⟩ := Metric.mem_nhds_iff.mp (h a x)
  refine ⟨V ∩ Metric.ball (a.val, a.val, x) d, inter_mem hV (Metric.ball_mem_nhds _ hd),
    G, hG.mono Set.inter_subset_left, ?_⟩
  intro s t y hy
  exact (e s t y hy.1).trans (he (a := (s, t, y)) hy.2)

omit [FiniteDirect.Regularity] in
/-- A relation valid near every diagonal point has a uniform radius
if it already holds outside one spatial ball. -/
private lemma tube (P : Δ k × Δ k × Δ k × E n → Prop)
    (h : ∀ a x, ∀ᶠ p in 𝓝 (a, a, a, x), P p)
    (R : ℝ) (ext : ∀ a b c x, R < ‖x‖ → P (a, b, c, x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ a b c, dist a b < r → dist a c < r → ∀ x, P (a, b, c, x) := by
  let d : Δ k × E n → Δ k × Δ k × Δ k × E n := fun z => (z.1, z.1, z.1, z.2)
  have hd : Continuous d := by fun_prop
  let K := d '' (Set.univ ×ˢ Metric.closedBall 0 R)
  have hc : IsCompact K := (isCompact_univ.prod (isCompact_closedBall 0 R)).image hd
  have hi : K ⊆ interior {p | P p} := by
    rintro _ ⟨⟨a, x⟩, _, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (h a x)
  obtain ⟨r, hr, ht⟩ := hc.exists_thickening_subset_open isOpen_interior hi
  refine ⟨r, hr, ?_⟩
  intro a b c hab hac x
  rcases le_or_gt ‖x‖ R with hx | hx
  · have hm : d (a, x) ∈ K := ⟨(a, x), ⟨Set.mem_univ _, mem_closedBall_zero_iff.mpr hx⟩, rfl⟩
    apply interior_subset (s := {p | P p})
    apply ht
    refine Metric.mem_thickening_iff.mpr ⟨d (a, x), hm, ?_⟩
    rw [dist_comm]
    simp only [d, Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hr, hab, hac, hr⟩
  exact ext a b c x hx

/-- The coordinate projection itself is a joint smooth extension on
the open exterior, with no restriction on the parameter points. -/
private lemma exterior {R : ℝ} (s : ∀ a b x, R < ‖x‖ → T a b x = x)
    (a b : Δ k) (x : E n) (hx : R < ‖x‖) : Regular T a b x := by
  let V := {p : Parameters k × Parameters k × E n | R < ‖p.2.2‖}
  have hV : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  exact ⟨V, hV.mem_nhds hx, fun p => p.2.2,
    (contDiff_snd.comp contDiff_snd).contDiffOn, fun t u y hy => (s t u y hy).symm⟩

/-- The radius can be chosen to give joint regularity at every close
pair as well as the triangle law. -/
lemma regular_uniform (h : Local T) :
    ∃ r : ℝ, 0 < r ∧ Triangle T r ∧
      ∀ a b, dist a b < r → ∀ x, Regular T a b x := by
  obtain ⟨R, s⟩ := h.support
  let P : Δ k × Δ k × Δ k × E n → Prop :=
    fun p => Flat T p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ Regular T p.1 p.2.1 p.2.2.2
  have hP : ∀ a x, ∀ᶠ p in 𝓝 (a, a, a, x), P p := by
    intro a x
    let j : Δ k × Δ k × Δ k × E n → Δ k × Δ k × E n :=
      fun p => (p.1, p.2.1, p.2.2.2)
    have hj : Continuous j := by fun_prop
    exact (h.law a x).and ((hj.tendsto (a, a, a, x)).eventually (h.smooth a x).eventually)
  have he : ∀ a b c x, R < ‖x‖ → P (a, b, c, x) := by
    intro a b c x hx
    refine ⟨?_, exterior s a b x hx⟩
    change T b c (T a b x) = T a c x
    rw [s a b x hx, s b c x hx, s a c x hx]
  obtain ⟨r, hr, e⟩ := tube P hP R he
  exact ⟨r, hr, fun a b c hab _ hac x => (e a b c hab hac x).1,
    fun a b hab x => (e a b a hab (by rwa [dist_self]) x).2⟩

lemma local_uniform (h : Local T) : ∃ r : ℝ, 0 < r ∧ Triangle T r ∧ Spatial T r := by
  obtain ⟨r, hr, ht, hs⟩ := regular_uniform h
  exact ⟨r, hr, ht, fun a b hab => contDiff_iff_contDiffAt.mpr fun x => (hs a b hab x).spatial⟩

omit [FiniteDirect.Regularity] in
lemma agree_uniform (hT : Supported T) (hU : Supported U) (h : Agree T U) :
    ∃ r : ℝ, 0 < r ∧ Near T U r := by
  obtain ⟨R, s⟩ := hT
  obtain ⟨S, t⟩ := hU
  let P : Δ k × Δ k × Δ k × E n → Prop :=
    fun p => T p.1 p.2.1 p.2.2.2 = U p.1 p.2.1 p.2.2.2
  have hP : ∀ a x, ∀ᶠ p in 𝓝 (a, a, a, x), P p := by
    intro a x
    let j : Δ k × Δ k × Δ k × E n → Δ k × Δ k × E n :=
      fun p => (p.1, p.2.1, p.2.2.2)
    have hj : Continuous j := by fun_prop
    exact (hj.tendsto (a, a, a, x)).eventually (h a x)
  have he : ∀ a b c x, max R S < ‖x‖ → P (a, b, c, x) := by
    intro a b c x hx
    exact (s a b x ((max_lt_iff.mp hx).1)).trans (t a b x ((max_lt_iff.mp hx).2)).symm
  obtain ⟨r, hr, e⟩ := tube P hP _ he
  exact ⟨r, hr, fun a b hab => funext fun x => e a b a hab (by rwa [dist_self]) x⟩

end FiniteTransport.Plaque
