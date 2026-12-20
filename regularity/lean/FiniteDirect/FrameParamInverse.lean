import FiniteDirect.Order
import FiniteDirect.FrameInverse

/-!
# A local inverse with parameters

A single Cʳ inverse is used on an open neighborhood. This makes
the construction applicable to families meeting simplex corners.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : V × E → E} {a : V} {y : E}

def forward (f : V × E → E) (z : V × E) := (z.1,f z)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
lemma forward_injective
    (hs : ContDiffAt ℝ FiniteDirect.order f (a,y))
    (hu : IsUnit (fderiv ℝ (fun z => f (a,z)) y)) :
    Function.Injective (fderiv ℝ (forward f) (a,y)) := by
  let T := fderiv ℝ (forward f) (a,y)
  have hd : HasFDerivAt (forward f) T (a,y) :=
    ((contDiffAt_fst.prodMk hs).differentiableAt (by simp)).hasFDerivAt
  have h₁ (v : V × E) : (T v).1 = v.1 :=
    DFunLike.congr_fun (hd.fst.unique hasFDerivAt_fst) v
  have h₂ := hd.snd.comp y (f := fun v => (a,v)) (hasFDerivAt_prodMk_right (𝕜:=ℝ) a y)
  have h₃ (w : E) : fderiv ℝ (fun v => f (a,v)) y w = (T (0,w)).2 :=
    DFunLike.congr_fun h₂.fderiv w
  obtain ⟨L,hL⟩ := hu
  refine (injective_iff_map_eq_zero T).mpr ?_
  rintro ⟨v,w⟩ h
  have e : v = 0 := (h₁ (v,w)).symm.trans (congrArg Prod.fst h)
  subst v
  refine Prod.ext rfl ?_
  change w = 0
  apply (ContinuousLinearEquiv.ofUnit L).injective
  change L.val w = L.val 0
  rw [map_zero,hL,h₃,h]
  rfl

structure PairAt (f g : V × E → E) (a : V) (y : E) : Prop where
  smooth : ∀ᶠ p in 𝓝 (a,y), ContDiffAt ℝ FiniteDirect.order f p
  back : ∀ᶠ p in 𝓝 (a,f (a,y)), ContDiffAt ℝ FiniteDirect.order g p
  left : ∀ᶠ p in 𝓝 (a,y), g (p.1,f p) = p.2
  right : ∀ᶠ p in 𝓝 (a,f (a,y)), f (p.1,g p) = p.2

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
lemma PairAt.cancel (h : PairAt f g a y) : g (a,f (a,y)) = y :=
  h.left.self_of_nhds

lemma inverse_at (hs : ∀ᶠ p in 𝓝 (a,y), ContDiffAt ℝ FiniteDirect.order f p)
    (hu : IsUnit (fderiv ℝ (fun z => f (a,z)) y)) :
    ∃ g, PairAt f g a y := by
  have hw : ∀ᶠ p in 𝓝 (a,y), ContDiffAt ℝ FiniteDirect.order (forward f) p :=
    hs.mono fun _ h => contDiffAt_fst.prodMk h
  obtain ⟨L,hL,hf⟩ := chart_of_unit hw (unit_of_injective _
    (forward_injective hs.self_of_nhds hu))
  have h₀ : (a,f (a,y)) ∈ L.map.target := by
    rw [show (a,f (a,y)) = L.map (a,y) from (congrFun hf (a,y)).symm]
    exact L.map.map_source hL
  have h₁ := L.map.open_source.eventually_mem hL
  have h₂ := L.map.open_target.eventually_mem h₀
  refine ⟨fun z => (L.map.symm z).2,hs,?_,?_,?_⟩
  · exact h₂.mono fun _ h => (L.back.contDiffAt (L.map.open_target.mem_nhds h)).snd
  · filter_upwards [h₁] with p hp
    exact congrArg Prod.snd ((congrArg L.map.symm (congrFun hf p).symm).trans
      (L.map.left_inv hp))
  · filter_upwards [h₂] with p hp
    have e : forward f (L.map.symm p) = p :=
      (congrFun hf _).symm.trans (L.map.right_inv hp)
    have e₁ : (L.map.symm p).1 = p.1 := (congrArg Prod.fst e : (forward f _).1 = p.1)
    rw [←e₁]
    exact (congrArg Prod.snd e : (forward f _).2 = p.2)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
lemma PairAt.near (h : PairAt f g a y) :
    ∀ᶠ p in 𝓝 (a,y), PairAt f g p.1 p.2 := by
  have hf : ContinuousAt (forward f) (a,y) :=
    continuousAt_fst.prodMk h.smooth.self_of_nhds.continuousAt
  filter_upwards [eventually_eventually_nhds.mpr h.smooth,
    hf.eventually (eventually_eventually_nhds.mpr h.back),
    eventually_eventually_nhds.mpr h.left,hf.eventually (eventually_eventually_nhds.mpr h.right)]
    with p s b l r using ⟨s,b,l,r⟩

end Front
end FiniteOrderTools.FiniteGerms
