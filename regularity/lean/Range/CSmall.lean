import Range.CSmallJet
import Range.CSmallAffine
import FirstOrder.GMesh

/-! One affine mesh for all coordinates of a finite chain of plots. -/
noncomputable section
namespace HTRange.C
open FiniteTransport Filter FiniteOrderTools
open FiniteOrderTools.AffinePlot (bary Point)
open scoped Topology

variable {n r k p : ℕ} {M : Marks}

theorem Tiny.reparam {x : XObj n r Set.univ k} (hx : Tiny x)
    (f : Δ p → Δ k) (hf : Continuous f) : Tiny (x.reparam f hf) := by
  obtain ⟨R, hR⟩ := hx
  refine ⟨R, fun a b => ?_⟩
  rw [XObj.reparam_ratio]
  exact hR _ _

theorem AllTiny.reparam {x : YObj n r M Set.univ k} (hx : AllTiny x)
    (f : Δ p → Δ k) (hf : Continuous f) : AllTiny (x.reparam f hf) :=
  ⟨hx.1.reparam f hf, fun i l => (hx.2 i l).reparam f hf⟩

/-- Any continuous map with sufficiently small image works. -/
theorem tiny_mesh (p : ℕ) (x : XObj n r Set.univ k) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (f : Δ p → Δ k) (hf : Continuous f),
      (∀ a b, dist (f a).val (f b).val < δ) → Tiny (x.reparam f hf) := by
  obtain ⟨R, η, hη, h⟩ := tiny_radius x
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)] with δ hδ f hf hv
  refine ⟨R, fun a b => ?_⟩
  rw [XObj.reparam_ratio]
  exact h _ _ ((hv a b).trans hδ)

/-- The mark and length index sets may be empty. -/
theorem allTiny_mesh (p : ℕ) (x : YObj n r M Set.univ k) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (f : Δ p → Δ k) (hf : Continuous f),
      (∀ a b, dist (f a).val (f b).val < δ) → AllTiny (x.reparam f hf) := by
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i l, ∀ (f : Δ p → Δ k) (hf : Continuous f),
      (∀ a b, dist (f a).val (f b).val < δ) → Tiny ((x.entry i l).reparam f hf) :=
    eventually_all.mpr fun i => eventually_all.mpr fun l => tiny_mesh p (x.entry i l)
  filter_upwards [tiny_mesh p x.base, he] with δ hb h f hf hv
  exact ⟨hb f hf hv, fun i l => h i l f hf hv⟩

private theorem divide_fine {T : Strip.Obj} (A : Strip.Affine T)
    (P : T.simplex p → Prop) (z : T.Ch p)
    (h : ∀ x, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v : Strip.V p → Point p,
      (∀ i j, dist (v i).val (v j).val < δ) → P (A.read v x)) :
    ∃ l : ℕ, ∀ x ∈ (A.divide p l z).support, P x := by
  have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ z.support, ∀ v : Strip.V p → Point p,
      (∀ i j, dist (v i).val (v j).val < δ) → P (A.read v x) :=
    (eventually_all_finset z.support).mpr fun x _ => h x
  obtain ⟨δ,hδ,hpos⟩ := (hs.and self_mem_nhdsWithin).exists
  have u : 0 < (p:ℝ) + 1 := by positivity
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (div_pos (show 0 < δ from hpos) u)
    (by norm_num : (1:ℝ)/2 < 1)
  have hp : (p:ℝ) * (1/2:ℝ)^l < δ :=
    (mul_lt_mul_of_pos_right (lt_add_one (p:ℝ)) (by positivity)).trans
      ((lt_div_iff₀' u).mp hl)
  exact ⟨l, A.divide_support z P l hp hδ⟩

theorem divide_tiny (z : (strip (X n r Set.univ)).Ch p) :
    ∃ l : ℕ, ∀ x ∈ ((affineX n r Set.univ).divide p l z).support, Tiny x := by
  apply divide_fine (affineX n r Set.univ) Tiny z
  intro x
  filter_upwards [tiny_mesh p x] with δ h v hv
  exact h (bary v) (Box.affineContinuous v) (HTFirst.Time.bary_dist v hv)

theorem divide_allTiny (z : (strip (Y n r M Set.univ)).Ch p) :
    ∃ l : ℕ, ∀ x ∈ ((affineY n r M Set.univ).divide p l z).support, AllTiny x := by
  apply divide_fine (affineY n r M Set.univ) AllTiny z
  intro x
  filter_upwards [allTiny_mesh p x] with δ h v hv
  exact h (bary v) (Box.affineContinuous v) (HTFirst.Time.bary_dist v hv)

end HTRange.C
