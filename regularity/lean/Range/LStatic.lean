import Range.LStaticCore
import Range.LInverse

/-!
# Static pushforward of compactly supported plots

Only one fixed chart is needed around the actual compact support of a
plot. Injectivity on the specified source set handles its remaining points,
even if the source and target sets are neither compact nor open.
-/

noncomputable section
namespace HTRange.Local
open FiniteTransport Critical.Component Critical.Shift Equiv Set
variable {n r k : ℕ} {U V K W Z : Set (E n)}

namespace Static

/-- Work on an open coordinate neighborhood W of K. There is no requirement
that W be contained in U or that its whole image be contained in V. -/
theorem transfer_plot (F : OpenEquiv r W Z) (x : XObj n r U k)
    (hK : IsCompact K) (hk : K ⊆ U) (hw : K ⊆ W)
    (hs : ∀ t, Supported K (x.val.val t)) (hi : InjOn F.f U)
    (ht : MapsTo F.f K V) :
    ∃ y : XObj n r V k, Sends F.f x y := by
  let p (t : Δ k) := lifted F hw (x.val.val t) (hs t)
  let q : Plot (E n) r k :=
    ⟨p, family F hK hw hs x.val.regular, starts F hw _ _ x.val.start⟩
  have ho (t : Δ k) : Supported (F.f '' K) (p t) :=
    fun _ hy => outside F _ hy
  let y : XObj n r V k := ⟨q,F.f '' K,compact_image F hK hw,ht.image_subset,ho⟩
  refine ⟨y,?_,fun t a ha => ho t a (fun hm => ha (image_mono hk hm))⟩
  intro t a ha
  by_cases h : a ∈ K
  · exact inside F hw (x.val.val t) h
  have he : F.f a ∉ F.f '' K := by
    rintro ⟨b,hb,e⟩
    exact h ((hi (hk hb) ha e) ▸ hb)
  rw [hs t a h]
  exact ho t _ he

/-- Produce an ordinary open coordinate change for the selected compact
support while keeping the original global forward function. -/
theorem around (hr : 1 ≤ r) (F : ChartOn r Unit U) (hK : IsCompact K) (hk : K ⊆ U) :
    ∃ (W Z : Set (E n)) (G : OpenEquiv r W Z), K ⊆ W ∧ G.f = F.f () := by
  let P : ChartOn r Unit K :=
    ⟨F.f,F.jets,fun t => (F.inj t).mono hk, fun t x hx => F.reg t x (hk hx)⟩
  obtain ⟨g,W,hg,ho,hw,hl,hz⟩ := P.left hr hK ()
  let G : OpenEquiv r W (P.f () '' W) :=
    { f := P.f ()
      g := g
      source := ho
      target := hz
      left := fun _ hx => hl _ hx
      right := by
        rintro _ ⟨x,hx,rfl⟩
        rw [hl _ hx]
      into := fun _ hx => mem_image_of_mem _ hx
      back := by
        rintro _ ⟨x,hx,rfl⟩
        rwa [hl _ hx]
      reg := (P.jets.regular ()).contDiffOn
      invreg := hg.contDiffOn }
  exact ⟨_,_,G,hw,rfl⟩

end Static

/-- Compact support in an arbitrary source set allows a fixed chart to
transport every based simplex to a compact subset of its target. -/
theorem chart_push (hr : 1 ≤ r) (F : ChartOn r Unit U)
    (into : Set.MapsTo (F.f ()) U V) : CanPush r U V (F.f ()) := by
  intro k x
  obtain ⟨K,hK,hk,hs⟩ := x.property
  obtain ⟨W,Z,G,hw,he⟩ := Static.around hr F hK hk
  rw [← he]
  exact Static.transfer_plot G x hK hk hw hs (he.symm ▸ F.inj ())
    (he.symm ▸ into.mono_left hk)

/-- An existing open inverse works also in order zero. -/
theorem open_push (F : OpenEquiv r U V) : CanPush r U V F.f := by
  intro k x
  obtain ⟨K,hK,hk,hs⟩ := x.property
  exact Static.transfer_plot F x hK hk hk hs F.inj (F.into.mono_left hk)

end HTRange.Local
