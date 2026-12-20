import Range.LData
import Range.LCut

/-!
# A fixed coordinate change around one compact support

Three cutoffs supply a global jet formula for extension by the identity.
The first agrees with the source chart on the compact support. The second
extends the inverse on the entire support of a target cutoff. That last
cutoff ensures that no preimage outside the chart can contribute.
-/

noncomputable section
namespace HTRange.Local.Static
open FiniteTransport Critical.Component Critical.Shift Equiv Metric Set

variable {n r : ℕ} {K U V : Set (E n)}

open Classical in
def transfer (F : OpenEquiv r U V) (K : Set (E n)) (p : Perm (E n)) (y : E n) :=
  if y ∈ F.f '' K then F.f (p (F.g y)) else y

theorem inside (F : OpenEquiv r U V) (h : K ⊆ U) (p : Perm (E n))
    {x : E n} (hx : x ∈ K) :
    transfer F K p (F.f x) = F.f (p x) := by
  rw [transfer,ite_eq_left (mem_image_of_mem F.f hx),F.left (h hx)]

theorem outside (F : OpenEquiv r U V) (p : Perm (E n))
    {y : E n} (hy : y ∉ F.f '' K) : transfer F K p y = y := by
  rw [transfer,ite_eq_right hy]

theorem left (F : OpenEquiv r U V) (h : K ⊆ U) (p q : Perm (E n))
    (hp : Supported K p) (he : Function.LeftInverse q p) :
    Function.LeftInverse (transfer F K q) (transfer F K p) := by
  intro y
  by_cases hy : y ∈ F.f '' K
  · obtain ⟨x,hx,rfl⟩ := hy
    rw [inside F h p hx, inside F h q (hp.maps hx), he x]
  · rw [outside F p hy,outside F q hy]

def lifted (F : OpenEquiv r U V) (h : K ⊆ U) (p : Perm (E n))
    (hp : Supported K p) : Perm (E n) where
  toFun := transfer F K p
  invFun := transfer F K p⁻¹
  left_inv := left F h p p⁻¹ hp p.symm_apply_apply
  right_inv := left F h p⁻¹ p hp.inv p.apply_symm_apply

theorem compact_image (F : OpenEquiv r U V) (hK : IsCompact K) (h : K ⊆ U) :
    IsCompact (F.f '' K) :=
  hK.image_of_continuousOn (F.reg.continuousOn.mono h)

theorem global_map {f : E n → E n} (hf : ContDiffOn ℝ r f U) (ho : IsOpen U)
    (hK : IsCompact K) (h : K ⊆ U) :
    ∃ g : E n → E n, ContDiff ℝ r g ∧ ∀ x ∈ K, g x = f x := by
  obtain ⟨D,χ,hD,hd,hχ,onK,off⟩ := cutoff hK ho h
  refine ⟨_,smooth_cut hf ho hD hd hχ off,fun x hx => ?_⟩
  rw [(onK x hx).self_of_nhds, one_smul]

/-- The same calculation applies to the given permutations and to their
inverses. The parameter is only topological. -/
theorem jets {T : Type} [TopologicalSpace T] (F : OpenEquiv r U V)
    (hK : IsCompact K) (h : K ⊆ U) {p : T → Perm (E n)}
    (hp : ∀ t, Supported K (p t)) (hs : Jets r (fun t => (p t : E n → E n))) :
    Jets r (fun t => transfer F K (p t)) := by
  obtain ⟨f,hf,hfe⟩ := global_map F.reg F.source hK h
  have hi : F.f '' K ⊆ V := (F.into.mono_left h).image_subset
  obtain ⟨D,χ,hD,hd,hχ,onK,off⟩ := cutoff (compact_image F hK h) F.target hi
  obtain ⟨g,hg,hge⟩ := global_map F.invreg F.target hD hd
  let v : T → E n → E n := fun t => (f ∘ (p t) ∘ g) - (f ∘ g)
  have hv : Jets r v :=
    ((Jets.const hf).comp (hs.comp (Jets.const hg))).sub (Jets.const (hf.comp hg))
  have he : (fun t => transfer F K (p t)) = fun t => id + (fun y => χ y • v t y) := by
    funext t y
    change transfer F K (p t) y = y + χ y • v t y
    by_cases hy : y ∈ F.f '' K
    · have hyD : y ∈ D := by
        by_contra e
        exact zero_ne_one ((off y e).symm.trans (onK y hy).self_of_nhds)
      have h1 := (onK y hy).self_of_nhds
      obtain ⟨x,hx,rfl⟩ := hy
      rw [inside F h _ hx,h1,one_smul]
      change F.f (p t x) = F.f x + (f (p t (g (F.f x))) - f (g (F.f x)))
      rw [hge _ hyD,F.left (h hx),hfe _ hx,hfe _ ((hp t).maps hx),add_sub_cancel]
    rw [outside F _ hy]
    by_cases hyD : y ∈ D
    · have hn : g y ∉ K := by
        rw [hge _ hyD]
        exact fun hm => hy ⟨F.g y,hm,F.right (hd hyD)⟩
      have hz : v t y = 0 := by
        change f (p t (g y)) - f (g y) = 0
        rw [hp t _ hn,sub_self]
      rw [hz,smul_zero,add_zero]
    · rw [off y hyD,zero_smul,add_zero]
  rw [he]
  exact (Jets.const contDiff_id).add (mul_jets hv hχ)

theorem family {T : Type} [TopologicalSpace T] (F : OpenEquiv r U V)
    (hK : IsCompact K) (h : K ⊆ U) {p : T → Perm (E n)}
    (hp : ∀ t, Supported K (p t)) (hs : Family r p) :
    Family r (fun t => lifted F h (p t) (hp t)) := by
  obtain ⟨R,hR⟩ := (compact_image F hK h).isBounded.subset_closedBall 0
  refine ⟨⟨R,fun t y hy => outside F (p t) (fun e => hy (hR e))⟩,
    jets F hK h hp hs.jets,?_⟩
  exact (jets F hK h (p:=fun t => (p t)⁻¹) (fun t => (hp t).inv) hs.inv_jets).regular

theorem starts (F : OpenEquiv r U V) (h : K ⊆ U) (p : Perm (E n))
    (hp : Supported K p) (he : p = 1) : lifted F h p hp = 1 := by
  apply Perm.ext
  intro y
  by_cases hy : y ∈ F.f '' K
  · obtain ⟨x,hx,rfl⟩ := hy
    exact (inside F h p hx).trans (congrArg (fun t : Perm (E n) => F.f (t x)) he)
  exact outside F p hy

end HTRange.Local.Static
