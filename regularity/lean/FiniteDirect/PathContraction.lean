import FiniteDirect.PathTransport

/-! A local homomorphism on a contractible topological group determines
a global homomorphism. The target group carries no topology. -/

noncomputable section
open Topology Filter Set unitInterval
namespace FiniteOrderTools.Paths
variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group E]

structure Contraction (H : Type) [Group H] [TopologicalSpace H] where
  p : I → H → H
  start : ∀ x, p 0 x = 1
  stop : ∀ x, p 1 x = x
  anchor : ∀ t, p t 1 = 1
  joint : Continuous (fun u : I × H => p u.1 u.2)

theorem get_contraction (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [ContractibleSpace H] : Nonempty (Contraction H) := by
  obtain ⟨z,⟨c⟩⟩ := (contractible_iff_id_nullhomotopic H).mp inferInstance
  let p := fun t x => c.symm (t,x) * (c.symm (t,1))⁻¹
  refine ⟨⟨p,fun x => ?_,fun x => ?_,fun t => ?_,?_⟩⟩
  · simp [p]
  · simp [p]
  · simp [p]
  · exact c.symm.continuous.mul
      (c.symm.continuous.comp (continuous_fst.prodMk continuous_const)).inv

namespace Contraction
variable (C : Contraction H)
omit [IsTopologicalGroup H] in
lemma cont (x : H) : Continuous (fun t => C.p t x) :=
  C.joint.comp (continuous_id.prodMk continuous_const)

lemma uniform (U : Set H) (hu : U ∈ 𝓝 (1 : H)) (x : H) :
    ∀ᶠ y in 𝓝 x, ∀ t, C.p t y * (C.p t x)⁻¹ ∈ U := by
  let d := fun z : I × H => C.p z.1 z.2 * (C.p z.1 x)⁻¹
  have hd : Continuous d := C.joint.mul ((C.cont x).comp continuous_fst).inv
  obtain ⟨V,hV,ho,h1⟩ := mem_nhds_iff.mp hu
  have e : (Set.univ : Set I) ×ˢ ({x} : Set H) ⊆ d ⁻¹' V := by
    rintro ⟨t,y⟩ ⟨_,hy⟩
    change y = x at hy
    subst y
    simpa [d] using h1
  obtain ⟨a,b,_,hb,ha,hx,hs⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (ho.preimage hd) e
  filter_upwards [hb.mem_nhds (hx (mem_singleton x))] with y hy t
  exact hV (hs (show (t,y) ∈ a ×ˢ b from ⟨ha (mem_univ t),hy⟩))
end Contraction

namespace Small
variable (L : Small H E)

lemma nearby_path {p q : I → H} (hp : Continuous p) (hq : Continuous q)
    (h : ∀ t, q t * (p t)⁻¹ ∈ L.U)
    {v : I → E} (hv : ∀ t, L.Follows p v t) :
    ∀ t, L.Follows q (fun s => L.f (q s * (p s)⁻¹) * v s) t := by
  intro t
  filter_upwards [hv t,L.near p hp t,L.near q hq t] with s he hn hm
  rw [he,←mul_assoc,←mul_assoc, ← L.law _ (h _) _ hn,← L.law _ hm _ (h _)]
  simp [mul_assoc]

/-- A choice of lifts along the contraction becomes a global section
with the correct change-of-endpoint rule. -/
lemma endpoints (C : Contraction H) :
    ∃ S : H → E, S 1 = 1 ∧ L.Follows id S 1 ∧ ∀ x, L.Follows id S x := by
  choose lift init follows using fun x => L.path_lift _ (C.cont x)
  have h1 : lift 1 1 = 1 := by
    apply L.follows_unique (p:=fun t => C.p t 1) (v:=lift 1) (w:=fun _ => 1) (follows 1) _ 0 (init 1)
    intro t
    exact Eventually.of_forall fun s => by simp [C.anchor,L.one]
  have h (x : H) : L.Follows id (fun z => lift z 1) x := by
    filter_upwards [C.uniform L.U L.nb x] with y hy
    have he := L.nearby_path (C.cont x) (C.cont y) hy (follows x)
    have h0 : lift y 0 = L.f (C.p 0 y * (C.p 0 x)⁻¹) * lift x 0 := by
      simp [C.start, init, L.one]
    have endpt := L.follows_unique (follows y) he 0 h0 1
    simpa only [C.stop,id_eq] using endpt
  exact ⟨_,h1,h 1,h⟩

lemma hom_of_follows [PreconnectedSpace H] {S : H → E}
    (h1 : S 1 = 1) (h : ∀ x, L.Follows id S x) (x y : H) : S (x*y) = S x * S y := by
  have hleft : ∀ u, L.Follows (fun u => u*y) (fun u => S (u*y)) u := by
    intro u
    exact (continuous_id.mul continuous_const).continuousAt.eventually (h (u*y))
  have hright : ∀ u, L.Follows (fun u => u*y) (fun u => S u * S y) u := by
    intro u
    filter_upwards [h u] with z hz
    rw [hz]
    simp [mul_assoc]
  exact L.follows_unique hleft hright 1 (by simp [h1]) x

/-- Extend the local rule and any section equality back to the whole group. -/
theorem extend [ContractibleSpace H] {G : Type} [Group G] (π : E →* G) (ι : H →* G)
    (hs : ∀ x ∈ L.U, π (L.f x) = ι x) :
    ∃ S : H →* E, (∀ x, π (S x) = ι x) ∧ ∀ᶠ x in 𝓝 (1:H), S x = L.f x := by
  obtain ⟨C⟩ := get_contraction H
  obtain ⟨S,h1,he,h⟩ := L.endpoints C
  refine ⟨⟨⟨S,h1⟩,L.hom_of_follows h1 h⟩,?_,?_⟩
  · show ∀ x, π (S x) = ι x
    apply propagate (P:=fun x => π (S x) = ι x) 1 (by simp [h1])
    intro x
    filter_upwards [h x,L.near id continuous_id x] with y hxy hy
    rw [hxy,map_mul,hs _ hy,id_eq,id_eq,map_mul,map_inv,mul_assoc]
    constructor
    · intro h0; rw [h0, inv_mul_cancel, mul_one]
    · intro h0
      have heq : (ι x)⁻¹ * π (S x) = 1 := mul_left_cancel
        (show ι y * ((ι x)⁻¹ * π (S x)) = ι y * 1 by rw [h0,mul_one])
      calc
        _ = ι x * ((ι x)⁻¹ * π (S x)) := (mul_inv_cancel_left ..).symm
        _ = _ := by rw [heq,mul_one]
  · show ∀ᶠ x in 𝓝 (1:H), S x = L.f x
    filter_upwards [he] with x hx
    simpa [h1] using hx
end Small
end FiniteOrderTools.Paths
