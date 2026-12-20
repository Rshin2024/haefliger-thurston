import Range.SBundle
import Range.SMaskSplit
import Range.TAdmit
import Range.BPatch
import Range.QScale

/-! Pulling a placed family through any vertex map. The based plot stays
inside each occupied slot, including under the inverse used for rebasing. -/
noncomputable section
namespace HTRange
open FiniteTransport Critical.Component

variable {n r p B k j d : ℕ} {M : Marks}
variable {D : Set (Addr p)}

/-- An individual legal slot is relatively clopen in the compact carrier. -/
theorem Grid.Good.slot_split {g : Grid p n d B} (hg : g.Good) (ha : ∀ a ∈ D, Legal B a)
    {a : Addr p} (h : a ∈ D) : Split (g.K D) (g.slot a) := by
  have hs := S.mask_split hg ha (Admissible.singleton B a)
  have he : D ∩ {a} = ({a} : Set (Addr p)) :=
    Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h)
  rw [he] at hs
  have hk : g.K {a} = g.slot a := by simp [Grid.K, Grid.slot]
  rwa [hk] at hs

variable {g : Grid p n (r-1) B}

theorem S.placed_unit {U : Set (Addr p)} (hg : g.Good) (hU : ∀ a ∈ U, Legal B a)
    {f : U → XObj n r Set.univ k} {u : XObj n r (g.K U) k} (hp : g.PlacesX U f u)
    (a : U) (s : Δ k) (x : E n) (hx : ‖x‖ ≤ 1) :
    ‖(f a).val.val s x‖ ≤ 1 := by
  apply (g.chart_mem a.val _).mp
  rw [← hp.chart a s x hx]
  exact (u.mem_split (hg.slot_split hU a.property) s _).mpr ((g.chart_mem _ _).mpr hx)

namespace Grid.PlacesX
variable {f : D → XObj n r Set.univ k} {u : XObj n r (g.K D) k}

/-- Read the inverse in the same chart. Its preimage remains in the slot. -/
theorem inv_read (h : g.PlacesX D f u) (hg : g.Good) (ha : ∀ a ∈ D, Legal B a)
    (a : D) (s : Δ k) (x : E n) (hx : ‖x‖ ≤ 1) :
    ∃ y : E n, ‖y‖ ≤ 1 ∧
      (u.val.val s).symm (g.chart a.val x) = g.chart a.val y ∧
      ((f a).val.val s).symm x = y := by
  obtain ⟨y, he⟩ := (g.sim a.val).surjective ((u.val.val s).symm (g.chart a.val x))
  rw [Grid.sim_apply] at he
  have hy : ‖y‖ ≤ 1 := by
    apply (g.chart_mem a.val y).mp
    rw [he]
    exact (u.inv_mem_split (hg.slot_split ha a.property) s _).mpr
      ((g.chart_mem a.val x).mpr hx)
  have hxy : (f a).val.val s y = x := by
    apply (g.sim a.val).injective
    rw [Grid.sim_apply, Grid.sim_apply, ← h.chart a s y hy, he]
    exact (u.val.val s).apply_symm_apply _
  exact ⟨y, hy, he.symm, ((f a).val.val s).symm_apply_eq.mpr hxy.symm⟩

theorem pull (h : g.PlacesX D f u) (v : Fin (j+1) → Fin (k+1))
    (hg : g.Good) (ha : ∀ a ∈ D, Legal B a) :
    g.PlacesX D (fun a => (f a).pull v) (u.pull v) where
  chart a s x hx := by
    let t := stdSimplex.map v (origin j)
    obtain ⟨y, hy, hu, hf⟩ := h.inv_read hg ha a t x hx
    change u.val.val (stdSimplex.map v s) ((u.val.val t).symm (g.chart a.val x)) =
      g.chart a.val ((f a).val.val (stdSimplex.map v s) (((f a).val.val t).symm x))
    rw [hu, hf]
    exact h.chart a _ y hy
  off s x hx := by
    let t := stdSimplex.map v (origin j)
    have hinv : (u.val.val t).symm x = x :=
      (u.val.val t).symm_apply_eq.mpr (h.off t x hx).symm
    change u.val.val (stdSimplex.map v s) ((u.val.val t).symm x) = x
    rw [hinv]
    exact h.off _ x hx

end Grid.PlacesX

theorem Grid.Places.pull {f : D → YObj n r M Set.univ k} {u : YObj n r M (g.K D) k}
    (h : g.Places D f u) (v : Fin (j+1) → Fin (k+1))
    (hg : g.Good) (ha : ∀ a ∈ D, Legal B a) :
    g.Places D (fun a => (f a).pull v) (u.pull v) :=
  ⟨h.base.pull v hg ha, fun i l => (h.entry i l).pull v hg ha⟩

namespace S

theorem Bundle.places_pull {z : Seeds n r p M}
    (b : Bundle g z) (hg : g.Good) (s : Cell p B k) (x : z.support)
    (v : Fin (j+1) → Fin (k+1)) :
    g.Places s.val.slots (fun a => readAt B (s.V ∘ v) x.val a.val) ((b.u s x).pull v) := by
  have he (a : s.val.slots) : (readAt B s.V x.val a.val).pull v =
      readAt B (s.V ∘ v) x.val a.val := readAt_face B s.V x.val a.val v
  have h := (b.places s x).pull v hg (fun _ ha => ha.1)
  simp only [he] at h
  exact h

end S
end HTRange
