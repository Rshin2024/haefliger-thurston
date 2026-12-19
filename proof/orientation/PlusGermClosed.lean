import PlusGermRetraction

/-!
# The oriented realizations are closed subspaces

An oriented point is detected on pairs of live cuts. A negative
transition remains visible on an open neighborhood of that point.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology
open Filter ReadCut Hur Set

namespace System
variable {n k : ℕ} (L : System n) {r s : ℝ}

def Pure (z : L.D.Space) : Prop :=
  ∀ r s, Live L.D r z → Live L.D s z → Positive (edge (G n) r s (L.linear.realize z))

lemma pure_of_forget (z : L.oriented.Space) : L.Pure (L.forget.realize z) := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨k,t,a⟩ := p
    rintro r s ⟨i,hi⟩ ⟨j,hj⟩
    exact (congrArg Positive (edge_cell (L.linear.app k a.val) hi hj)).mpr (a.property i j)

lemma pure_cell {t : S k} {a : L.D.obj k} (h : L.Pure (L.D.cell t a)) (e : ¬Rim t) :
    L.PositiveAt a := by
  have g (i : IX k) : ∃ r, At t r i :=
    at_exists (lt_of_le_of_ne (t.property.1 i) (fun h => e ⟨i,h.symm⟩))
  intro i j
  obtain ⟨r,hr⟩ := g i
  obtain ⟨s,hs⟩ := g j
  exact (congrArg Positive (edge_cell (L.linear.app k a) hr hs)).mp
    (h r s ⟨i,hr⟩ ⟨j,hs⟩)

lemma pure_range (t : S k) (a : L.D.obj k) (h : L.Pure (L.D.cell t a)) :
    L.D.cell t a ∈ range L.forget.realize := by
  induction k with
  | zero => exact ⟨L.oriented.cell t ⟨a,L.pure_cell h (rim_empty t)⟩,rfl⟩
  | succ k ih =>
    by_cases e : Rim t
    · obtain ⟨i,v,rfl⟩ := rim_insert e
      rw [Diagram.cell_glue] at h ⊢
      exact ih v _ h
    exact ⟨L.oriented.cell t ⟨a,L.pure_cell h e⟩,rfl⟩

lemma range_pure : range L.forget.realize = {z | L.Pure z} := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨v,rfl⟩
    exact L.pure_of_forget v
  induction z using Quot.ind with
  | mk a => exact L.pure_range a.2.1 a.2.2

lemma range_closed : IsClosed (range L.forget.realize) := by
  rw [L.range_pure,← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  change ¬ L.Pure z at hz
  unfold Pure at hz
  push Not at hz
  obtain ⟨r,s,hr,hs,h⟩ := hz
  have hl (a : ℝ) (e : Live L.D a z) : LiveAt a (L.linear.realize z) := by
    induction z using Quot.ind with | mk p => exact e
  have c := edge_continuous (hl r hr) (hl s hs)
  have w : ContinuousAt (fun y => edge (G n) r s (L.linear.realize y)) z :=
    c.comp L.linear.realize.continuous.continuousAt
  filter_upwards [(isOpen_live L.D r).mem_nhds hr,(isOpen_live L.D s).mem_nhds hs,
    w.preimage_mem_nhds ((positive_clopen n).isClosed.isOpen_compl.mem_nhds h)]
    with y hur hus hy
  exact fun g => hy (g r s hur hus)

lemma recover (b w : L.oriented.Space) (h : Live L.D r (L.forget.realize w)) :
    L.read b r 1 (L.forget.realize w) = w := by
  induction w using Quot.ind with
  | mk p =>
    obtain ⟨j,u,a⟩ := p
    obtain ⟨i,hi⟩ := h
    exact (L.read_at b 1 a.val hi).trans (congrArg (L.oriented.cell u)
      (L.orient_fixed a i (positive_one n)))

lemma injective : Function.Injective L.forget.realize := by
  intro x y e
  obtain ⟨r,hr⟩ := exists_live _ (L.forget.realize x)
  exact (L.recover x x hr).symm.trans ((congrArg (L.read x r 1) e).trans
    (L.recover x y (e ▸ hr)))

lemma closed_embedding (b : L.oriented.Space) : Topology.IsClosedEmbedding L.forget.realize := by
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    L.forget.realize.continuous L.injective
  intro C hc
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  by_cases e : z ∈ range L.forget.realize
  · obtain ⟨w,rfl⟩ := e
    obtain ⟨r,hr⟩ := exists_live _ (L.forget.realize w)
    have d : L.read b r 1 (L.forget.realize w) ∈ Cᶜ := by
      rw [L.recover b w hr]
      exact fun h => hz ⟨w,h,rfl⟩
    filter_upwards [(isOpen_live L.D r).mem_nhds hr,
      (L.read_cont b 1 hr).preimage_mem_nhds (hc.isOpen_compl.mem_nhds d)]
      with u hu ht
    rintro ⟨v,hv,rfl⟩
    exact ht ((L.recover b v hu).symm ▸ hv)
  filter_upwards [L.range_closed.isOpen_compl.mem_nhds e] with y hy
  rintro ⟨v,_,rfl⟩
  exact hy ⟨v,rfl⟩

end System

theorem germ_embedding (n : ℕ) : Topology.IsClosedEmbedding (forgetGerm n) :=
  (germSystem n).closed_embedding (positiveOrigin n)

theorem linear_embedding (n : ℕ) : Topology.IsClosedEmbedding (forgetLinear n) :=
  (linearSystem n).closed_embedding (pole n)

end HaefligerThurston.Geometric.Plus
