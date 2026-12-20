import Range.QTransfer

/-!
# Transfer from joint transports back to continuous parameter plots

A sufficiently fine subdivision admits the straightening movie. Its final
chain lies in the joint subobject. Subtracting the correction for the
subdivision and movie from a joint filling recovers the original cycle.
-/

noncomputable section
namespace HTEndpoint

open HTRange Critical.Component FiniteTransport CategoryTheory.Limits
open FiniteOrderTools
open FiniteDirect (order)
open FiniteTransport.Box.Fold (send_mem)

variable [FiniteDirect.Regularity]

theorem strip_of_joint (n p : ℕ) (hr : 2 ≤ order)
    (h : Strip.Acyclic (Box.transports n) p) :
    Strip.Acyclic (strip (X n order Set.univ)) p := by
  have joint := HTRange.joint_acyclic_iff.mpr h
  intro k hk z hz
  let D := affineX n order Set.univ
  let H := C.movieX n order hr
  obtain ⟨l,hl⟩ := C.divide_tiny z
  obtain ⟨w,hw⟩ := C.straighten_cycle D H z hz l hl
    (fun x hx => C.movieX_false (x:=x) hr hx)
  let u := H.send true (k+1) (D.divide (k+1) l z)
  have hu : (jointPart n).Support u := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := send_mem H true (D.divide (k+1) l z) x hx
    exact C.movieX_true_joint (x:=y) hr (hl y hy)
  have du : (strip (X n order Set.univ)).d k u = 0 := by
    have e := (strip (X n order Set.univ)).d_sq w
    rw [hw,map_sub,hz,sub_zero] at e
    exact e
  obtain ⟨v,_,hv⟩ := joint k hk u hu du
  refine ⟨v-w,?_⟩
  change (strip (X n order Set.univ)).d (k+1) w = u-z at hw
  rw [map_sub,hv,hw,sub_sub_cancel]

theorem homology_of_joint (n p : ℕ) (hr : 2 ≤ FiniteDirect.order)
    (h : Strip.Acyclic (FiniteTransport.Box.transports n) p) :
    ∀ i : ℕ, 0 < i → i ≤ p →
      IsZero ((Critical.Component.source (FiniteTransport.E n) FiniteDirect.order).homology
        (ModuleCat.of ℤ ℤ) i) := by
  apply plot_consequence
  intro j hj
  rcases Nat.eq_zero_or_pos j with h₀|h₁
  · rw [h₀]
    exact fill_zero _
  · exact fill_of_strip (strip_of_joint n p hr h) j h₁ hj

end HTEndpoint
