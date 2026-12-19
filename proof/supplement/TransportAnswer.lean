import TransportQuestion
import TransportExact

/-!
# Comparison of the transport complexes

Forgetting proofs of admissibility embeds the free abelian group on
transports into the free abelian group on all families. Its image consists
exactly of the chains supported on valid families. Comparing the two face
formulas lets us apply the finite integral filling theorem in that image.
-/
noncomputable section
namespace IndependentTransport

variable {n d : ℕ}

/-- Positive support radii may be obtained by enlarging the ball.
A local extension on a neighborhood restricts to its open interior. -/
lemma admissible_iff (T : Family n d) : Admissible T ↔ SmoothTransport.Valid T := by
  constructor
  · rintro ⟨e, p, ⟨R, _, s⟩, f⟩
    refine ⟨fun a x => congrFun (e a) x, fun a b c x => congrFun (p a b c) x, ⟨R, ?_⟩, ?_⟩
    · intro a b x hx
      exact s a b (show x ∈ (Metric.closedBall 0 R)ᶜ from
        fun hm => hx.not_ge (mem_closedBall_zero_iff.mp hm))
    · intro a b x
      obtain ⟨U, hU, hx, F, hF, w⟩ := f a b x
      exact ⟨U, hU.mem_nhds hx, F, hF, fun t z h => (w t z h).symm⟩
  · intro h
    refine ⟨fun a => funext (h.identity a), fun a b c => funext (h.composition a b c), ?_, ?_⟩
    · obtain ⟨R, s⟩ := h.support
      refine ⟨max R 1, zero_lt_one.trans_le (le_max_right ..), ?_⟩
      intro a b x hx
      have h' : max R 1 < ‖x‖ := lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))
      exact s a b x ((le_max_left _ _).trans_lt h')
    · intro a b x
      obtain ⟨U, hU, F, hF, w⟩ := h.smooth a b x
      exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU, F,
        hF.mono interior_subset, fun t z hz => (w t z (interior_subset hz)).symm⟩

/-- The affine simplex map induced by skipping i pushes each coordinate
to its unique image, leaving coordinate i zero. -/
lemma inclusion_eq (i : Fin (d + 2)) (u : Point d) :
    inclusion i u = stdSimplex.map i.succAbove u := by
  apply Subtype.ext
  funext j
  change insert i u.val j = FunOnFinite.linearMap ℝ ℝ i.succAbove u.val j
  cases j using Fin.succAboveCases i
  · simp [insert_zero, FunOnFinite.linearMap_apply_apply]
  · simp [insert_other, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

lemma face_eq (i : Fin (d + 2)) (T : Transport n (d + 1)) :
    (face i T).val = SmoothTransport.face i T.val := by
  funext a b
  change T.val (inclusion i a) (inclusion i b) = _
  rw [inclusion_eq, inclusion_eq, SmoothTransport.face]

/-- Forget proofs of admissibility, keeping each integer coefficient. -/
def includeChain : Chain n d →ₗ[ℤ] SmoothTransport.Chain n d :=
  Finsupp.lmapDomain ℤ ℤ Subtype.val

lemma includeChain_injective : Function.Injective (includeChain (n := n) (d := d)) :=
  Finsupp.mapDomain_injective Subtype.val_injective

lemma includeChain_single (T : Transport n d) (m : ℤ) :
    includeChain (Finsupp.single T m) = Finsupp.single T.val m :=
  Finsupp.mapDomain_single

lemma smooth_chain (z : Chain n d) : SmoothTransport.Smooth (includeChain z) := by
  intro t ht
  have u : Finsupp.mapDomain Subtype.val z t ≠ 0 := Finsupp.mem_support_iff.mp ht
  obtain ⟨T, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero u
  exact (admissible_iff T.val).mp T.property

/-- Restrict the coefficient function to admissible families. Smoothness
ensures that every omitted coefficient vanishes. -/
lemma reindex (z : SmoothTransport.Chain n d) (h : SmoothTransport.Smooth z) :
    ∃ v : Chain n d, includeChain v = z := by
  refine ⟨z.subtypeDomain Admissible, ?_⟩
  apply Finsupp.ext
  intro T
  by_cases ht : Admissible T
  · let t : Transport n d := ⟨T, ht⟩
    exact Finsupp.mapDomain_apply Subtype.val_injective (z.subtypeDomain Admissible) t
  · have t0 : z T = 0 := by
      by_contra nz
      exact ht ((admissible_iff _).mpr (h _ (Finsupp.mem_support_iff.mpr nz)))
    rw [t0]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨u, rfl⟩
    exact ht u.property

/-- The alternating boundary agrees on each basis element, with the
same signs and no quotient by degeneracies. -/
lemma compare_boundary (z : Chain n (d + 1)) :
    includeChain (boundary d z) = SmoothTransport.boundary d (includeChain z) := by
  suffices includeChain.comp (boundary d (n := n)) =
      (SmoothTransport.boundary d).comp includeChain from LinearMap.congr_fun this z
  apply Finsupp.lhom_ext'
  intro T
  apply LinearMap.ext_ring
  change includeChain (boundary d (Finsupp.single T 1)) =
    SmoothTransport.boundary d (includeChain (Finsupp.single T 1))
  rw [boundary_generator, map_sum, includeChain_single, SmoothTransport.boundary,
    Finsupp.linearCombination_single, one_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, includeChain_single, face_eq]

theorem answer : Question := by
  intro n d hd z hz
  have cycle : SmoothTransport.boundary d (includeChain z) = 0 := by
    rw [← compare_boundary, hz, map_zero]
  obtain ⟨b, v, hb⟩ := SmoothTransport.finite_filling hd _ (smooth_chain z) cycle
  obtain ⟨c, rfl⟩ := reindex b v
  exact ⟨c, includeChain_injective ((compare_boundary c).trans hb)⟩

end IndependentTransport
