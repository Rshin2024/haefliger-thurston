import Range.TSlots
import Range.TDerivative
import Range.TPreimage
import Range.TImage
import Range.SMaskSplit

/-! # Spatial charts attached to face arrows -/
noncomputable section
namespace HTRange
open FiniteTransport Critical.Component

variable {p n d B : ℕ} {g : Grid p n d B}
variable {s t u : Shape p B}

theorem Shape.slots_admissible (s : Shape p B) (hB : 0 < B) : Admissible B s.slots := by
  have h := Admissible.forall_mem (B := B) (P := fun v a => Legal B (join B a (s.V v)))
    (fun v => Admissible.legal_join hB (s.V v))
  apply h.congr
  exact fun _ ha => ⟨fun h => ⟨ha,h⟩,fun h => h.2⟩

namespace Arrow

theorem image_admissible (f : Arrow s t) (hB : 0 < B) :
    Admissible B (f.map '' s.slots) :=
  (s.slots_admissible hB).joinImage hB f.w

theorem image_subset (f : Arrow s t) (hB : 0 < B) : f.map '' s.slots ⊆ t.slots :=
  Set.image_subset_iff.mpr fun _ ha => f.map_mem hB ha

theorem image_split (f : Arrow s t) (hB : 0 < B) (hg : g.Good) :
    Split (g.K t.slots) (g.K (f.map '' s.slots)) := by
  have h := S.mask_split hg t.legal (f.image_admissible hB)
  rwa [Set.inter_eq_self_of_subset_right (f.image_subset hB)] at h

private theorem unitId {x : ℝ} (hx : 0 < x) :
    IsUnit (x • ContinuousLinearMap.id ℝ (E n)) := by
  refine ⟨⟨_, x⁻¹ • ContinuousLinearMap.id ℝ (E n), ?_, ?_⟩,rfl⟩
  · exact ContinuousLinearMap.ext fun v => smul_inv_smul₀ hx.ne' v
  · exact ContinuousLinearMap.ext fun v => inv_smul_smul₀ hx.ne' v

theorem exists_chart (f : Arrow s t) (hB : 0 < B) (hg : g.Good) :
    ∃ C : ChartOn (d+1) Unit (g.K s.slots),
      ∀ a ∈ s.slots, ∀ x : E n, ‖x‖ ≤ 1 → C.f () (g.chart a x) = g.chart (f.map a) x := by
  obtain ⟨F,G,hF,hG,h⟩ := hg.move f.w
  have hf (a) (ha : a ∈ s.slots) (x : E n) (hx : ‖x‖ ≤ 1) :
      F (g.chart a x) = g.chart (f.map a) x :=
    (h a ha.1 (f.map_mem hB ha).1 x hx).1
  have hi : Set.EqOn (G ∘ F) _root_.id (g.K s.slots) := by
    apply g.K_eqOn (hG.continuous.comp hF.continuous) continuous_id
    intro a ha x hx
    simp only [Function.comp_apply, hf a ha x hx, id_eq]
    exact (h a ha.1 (f.map_mem hB ha).1 x hx).2
  have hinj : Set.InjOn F (g.K s.slots) := fun x hx y hy he =>
    (hi hx).symm.trans ((congrArg G he).trans (hi hy))
  have reg (x : E n) (hx : x ∈ g.K s.slots) : IsUnit (fderiv ℝ F x) := by
    rw [g.move_fderiv s.slots f.w hF hf x hx]
    exact unitId (pow_pos g.pos _)
  exact ⟨⟨fun _ => F, Jets.const (by simpa using hF), fun _ => hinj, fun _ => reg⟩, hf⟩

def chart (f : Arrow s t) (hB : 0 < B) (hg : g.Good) :
    ChartOn (d+1) Unit (g.K s.slots) :=
  (f.exists_chart hB hg).choose

theorem chart_apply (f : Arrow s t) (hB : 0 < B) (hg : g.Good)
    {a : Addr p} (ha : a ∈ s.slots) {x : E n} (hx : ‖x‖ ≤ 1) :
    (f.chart hB hg).f () (g.chart a x) = g.chart (f.map a) x :=
  (f.exists_chart hB hg).choose_spec a ha x hx


theorem chart_fderiv (f : Arrow s t) (hB : 0 < B) (hg : g.Good)
    (x : E n) (hx : x ∈ g.K s.slots) :
    fderiv ℝ ((f.chart hB hg).f ()) x =
      g.q ^ f.w.1 • ContinuousLinearMap.id ℝ (E n) :=
  g.move_fderiv s.slots f.w (by simpa using (f.chart hB hg).jets.regular ())
    (fun _ ha _ hx => f.chart_apply hB hg ha hx) x hx

theorem chart_straight (f : Arrow s t) (hB : 0 < B) (hg : g.Good) :
    Straight (f.chart hB hg) := by
  constructor
  · intro _ x hx
    exact ⟨_,pow_pos g.pos f.w.1,f.chart_fderiv hB hg x hx⟩
  · intro _ x y h
    rw [f.chart_fderiv hB hg x (h (left_mem_segment ℝ x y)),
        f.chart_fderiv hB hg y (h (right_mem_segment ℝ x y))]

theorem chart_image_of_subset (f : Arrow s t) (hB : 0 < B) (hg : g.Good)
    {S : Set (Addr p)} (hS : S ⊆ s.slots) :
    (f.chart hB hg).f () '' g.K S = g.K (f.map '' S) := by
  have hc := ((f.chart hB hg).jets.regular ()).continuous
  refine Set.Subset.antisymm ?_ ?_
  · apply Set.image_subset_iff.mpr
    apply closure_minimal _ (isClosed_closure.preimage hc)
    intro z hz
    obtain ⟨a,ha,hz⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨x,hx,rfl⟩ := g.exists_chart a hz
    rw [Set.mem_preimage, f.chart_apply hB hg (hS ha) hx]
    exact g.chart_mem_K (Set.mem_image_of_mem _ ha) hx
  · have hcomp := hg.compact S (fun _ ha => (hS ha).1)
    apply closure_minimal _ (hcomp.image hc).isClosed
    intro z hz
    obtain ⟨_,⟨a,ha,rfl⟩,hz⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨x,hx,rfl⟩ := g.exists_chart (f.map a) hz
    exact ⟨_, g.chart_mem_K ha hx, f.chart_apply hB hg (hS ha) hx⟩

theorem chart_image (f : Arrow s t) (hB : 0 < B) (hg : g.Good) :
    (f.chart hB hg).f () '' g.K s.slots = g.K (f.map '' s.slots) :=
  f.chart_image_of_subset hB hg Set.Subset.rfl

theorem chart_split (f : Arrow s t) (hB : 0 < B) (hg : g.Good) :
    Split (g.K t.slots) ((f.chart hB hg).f () '' g.K s.slots) := by
  rw [f.chart_image hB hg]
  exact f.image_split hB hg

theorem chart_mapsTo (f : Arrow s t) (hB : 0 < B) (hg : g.Good) :
    Set.MapsTo ((f.chart hB hg).f ()) (g.K s.slots) (g.K t.slots) :=
  fun _ hx => (f.chart_split hB hg).sub (Set.mem_image_of_mem _ hx)


theorem chart_id (s : Shape p B) (hB : 0 < B) (hg : g.Good)
    (x : E n) (hx : x ∈ g.K s.slots) :
    ((id s).chart hB hg).f () x = x := by
  have hc := (((id s).chart hB hg).jets.regular ()).continuous
  refine g.K_eqOn hc continuous_id ?_ hx
  intro a ha y hy
  rw [(id s).chart_apply hB hg ha hy, id_map]
  rfl

theorem chart_trans (f : Arrow s t) (f' : Arrow t u) (hB : 0 < B) (hg : g.Good)
    (x : E n) (hx : x ∈ g.K s.slots) :
    ((f.trans f').chart hB hg).f () x =
      (f'.chart hB hg).f () ((f.chart hB hg).f () x) := by
  have h₁ := ((f.chart hB hg).jets.regular ()).continuous
  have h₂ := ((f'.chart hB hg).jets.regular ()).continuous
  have h₃ := (((f.trans f').chart hB hg).jets.regular ()).continuous
  refine g.K_eqOn h₃ (h₂.comp h₁) ?_ hx
  intro a ha y hy
  rw [Function.comp_apply, (f.trans f').chart_apply hB hg ha hy, trans_map,
    f.chart_apply hB hg ha hy, f'.chart_apply hB hg (f.map_mem hB ha) hy]

end Arrow
end HTRange
