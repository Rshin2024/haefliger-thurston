import FactorActual

/-!
# Compact support of the exact transport errors

Off the inverse image of the extended support the displacement germ
vanishes. The two terms composed with the transport then have the
identity and zero germs, respectively.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry.Data
open Coordinates Partitions Set Metric Filter
open scoped ContDiff Topology

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {a : Atlas X} {δ η ε : ℝ} {g : X → X} (b : Data a δ η ε g)
  {r : ℕ}

def region := ⋃ i, b.T i ⁻¹' closedBall (0:X) (1+δ/8)

lemma region_compact [FiniteDimensional ℝ X] : IsCompact b.region :=
  isCompact_iUnion fun i => (b.T i).isClosedEmbedding.isCompact_preimage
    (isCompact_closedBall _ _)

lemma outside {x : X} (hx : x ∉ b.region) (i : Fin a.m) :
    g =ᶠ[𝓝 (b.T i x)] fun _ => 0 := by
  have hh : b.T i x ∉ closedBall (0:X) (1+δ/8) :=
    fun h => hx (mem_iUnion.mpr ⟨i,h⟩)
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
    (show b.T i x ∈ (closedBall (0:X) (1+δ/8))ᶜ from hh)] with y hy
  exact b.support y (by simpa [mem_closedBall] using hy)

lemma zero_germ {x : X} (hx : x ∉ b.region) (i : Fin a.m) (ψ : X → ℝ) :
    (ψ • g) =ᶠ[𝓝 (b.T i x)] fun _ => 0 := by
  filter_upwards [b.outside hx i] with y hy
  change ψ y • g y = 0
  rw [hy,smul_zero]

lemma cutoff_vanish (hr : 1 < r) {x : X} (hx : x ∉ b.region)
    (i : Fin a.m) (ψ : X → ℝ) (v : Fin r → X) :
    cutoffError ψ g (b.T i x) (b.directions i x v) = 0 := by
  rw [cutoffError, ((b.zero_germ hx i ψ).iteratedFDeriv ℝ r).eq_of_nhds,
    ((b.outside hx i).iteratedFDeriv ℝ r).eq_of_nhds,
    iteratedFDeriv_const_of_ne (by omega : r ≠ 0)]
  simp

lemma implicit_vanish (hr : 1 < r) {x : X} (hx : x ∉ b.region)
    (i : Fin a.m) (v : Fin r → X) : b.implicitLower i x v = 0 := by
  have hq : ⇑(b.Q i.castSucc) =ᶠ[𝓝 (b.T i x)] id := by
    filter_upwards [b.outside hx i] with y hy
    rw [b.value,hy,smul_zero,add_zero,id_eq]
  have he := hq.comp_tendsto ((b.T i).continuous.continuousAt (x := x)).tendsto
  rw [implicitLower,b.cutoff_vanish hr hx,zero_add,err,
    (he.iteratedFDeriv ℝ r).eq_of_nhds,(hq.iteratedFDeriv ℝ r).eq_of_nhds,
    id_zero hr,hq.fderiv_eq,fderiv_id]
  simp

lemma explicit_vanish (hr : 1 < r) {x : X} (hx : x ∉ b.region)
    (i : Fin a.m) (v : Fin r → X) : b.explicitLower i x v = 0 := by
  have hq := b.zero_germ hx i (a.ρ i)
  have he := hq.comp_tendsto ((b.T i).continuous.continuousAt (x := x)).tendsto
  rw [explicitLower,b.cutoff_vanish hr hx,zero_add,err,
    (he.iteratedFDeriv ℝ r).eq_of_nhds,(hq.iteratedFDeriv ℝ r).eq_of_nhds,
    hq.fderiv_eq]
  simp only [Function.comp_def,iteratedFDeriv_const_of_ne (by omega : r ≠ 0)]
  simp

section Arrays
variable {I : Type*} [Fintype I] [DecidableEq I]
  {c : Atlas (Space I)} {u : Space I → Space I} (d : Data c δ η ε u)

lemma lower_compact (hr : 1 < r) : HasCompactSupport (d.lower r) := by
  apply HasCompactSupport.intro d.region_compact
  intro x hx
  have h (i : Fin c.m) : d.impArray r i x = 0 :=
    PiLp.ext fun _ => d.implicit_vanish hr hx i _
  have h' (i : Fin c.m) : d.expArray r i x = 0 :=
    PiLp.ext fun _ => d.explicit_vanish hr hx i _
  simp [lower,h,h']

lemma major_compact (C : ℝ) (hr : 1 < r) : HasCompactSupport (d.major C r) := by
  apply HasCompactSupport.intro d.region_compact
  intro x hx
  have h (i : Fin c.m) : components I u r (d.T i x) = 0 := by
    apply PiLp.ext
    intro t
    rw [components_apply d.smooth, ((d.outside hx i).iteratedFDeriv ℝ r).eq_of_nhds,
      iteratedFDeriv_const_of_ne (by omega : r ≠ 0)]
    rfl
  simp [major,h]

end Arrays
end HaefligerThurston.Factor.Geometry.Data
