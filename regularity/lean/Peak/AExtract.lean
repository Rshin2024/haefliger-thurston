import Peak.AFinite
import Peak.APower
import Peak.ALimit
import Peak.AOrbit

/-! One mask per finite set gives a common bound, then a single orbit
with summable increments on the prescribed finite set of letters. -/
noncomputable section
namespace Peak.A
open scoped Classical

variable {d : Shape} {f : Fin d.p → Maps d} {F : Fin d.p → El d}

theorem orbit_of_trial (hf : ∀ j, uniformD (f j))
    (hflat : ∀ j, flat (forms (F j).val - forms (f j)))
    (ht : Trial f) (H : Finset (El d)) : Nonempty (Orbit F H) := by
  obtain ⟨m, C, hm, hc, h⟩ := ht
  have hG (g : El d) : uniformD g.val := g.property
  let K : El d → ℝ := fun g => (coeff_bound hc (hG g)).choose
  let H' : Finset (Maps d) := H.image Subtype.val
  have hH : ∀ g ∈ H', uniformD g := by
    intro g hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    exact hG a
  obtain ⟨B, _, hp⟩ := select_power hm hc H' hH
  suffices ∀ S : Finset (El d), ∃ α : Alpha d, Laws F H K B (↑S : Set (El d)) α by
    obtain ⟨α, hα⟩ := laws_limit this
    exact orbit_exists hα
  intro S
  let T : Finset (El d) := insert 1 S
  let A : T → El d := Subtype.val
  let e : T := ⟨1, Finset.mem_insert_self _ _⟩
  have he : A e = 1 := rfl
  have hr : (↑S : Set (El d)) ⊆ Set.range A := by
    intro a ha
    exact ⟨⟨a, Finset.mem_insert_of_mem ha⟩, rfl⟩
  obtain ⟨L, _, P, hP⟩ := h (↥T) inferInstance (fun a => (A a).val) e rfl (fun a => hG _)
  obtain ⟨l, hl, hs⟩ := hp hP
  refine ⟨packetAlpha P l e, ?_, ?_, ?_, ?_, ?_⟩
  · intro g i
    have hK : 1 ≤ K g := (coeff_bound hc (hG g)).choose_spec.1
    exact ((coeff_bound hc (hG g)).choose_spec.2 hP l i e (Or.inl rfl)).trans
      (mul_le_of_le_one_right (zero_le_one.trans hK) (hP.le l e))
  · intro g hg a ha i
    obtain ⟨b,rfl⟩ := hr ha
    rw [packet_inc hP, coeff_zero hP l (hG g) hg]
  · intro j i
    simpa only [he, and_true] using packet_hit hP hf hflat hl i j e
  · intro a ha
    obtain ⟨b,rfl⟩ := hr ha
    by_cases hb : P.rep l b = P.rep l e
    · left
      rw [← he]
      exact packet_same hP hb
    · right
      intro j i
      exact (packet_hit hP hf hflat hl i j b).trans (ite_eq_right fun h' => hb h'.2)
  · intro g hg i s hsub hpair
    exact (packet_energy hP l g i s (hsub.trans hr) hpair).trans
      (hs _ (Finset.mem_image_of_mem _ hg) i)

end Peak.A
