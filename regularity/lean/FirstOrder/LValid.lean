import FirstOrder.LPath

/-!
# Joint C¹ validity of the conjugation walk

Evaluate the inverse actor at the incoming time, then the given
transport on both parameters, then the actor at the outgoing time.
A single preimage of the ambient transport neighborhood suffices,
including at boundary points of either simplex.
-/
noncomputable section
namespace HTFirst.Local
open FiniteTransport Filter
open scoped ContDiff Topology

theorem walk_valid {n k : ℕ} {I : Type} (A : Actor n I) (t : Δ k → ℝ)
    (ht : Time t) (i : I) (u : Row n k) : FiniteTransport.Valid (walk A t i u) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a x
    rw [walk,u.property.identity,Equiv.apply_symm_apply]
  · intro a b c x
    simp only [walk,Equiv.symm_apply_apply,u.property.composition]
  · obtain ⟨R,hR⟩ := A.support i
    obtain ⟨S,hS⟩ := u.property.support
    refine ⟨max R S,?_⟩
    intro a b x hx
    have h := (le_max_left R S).trans_lt hx
    have hback : (A.path i (t a)).symm x = x :=
      (A.path i (t a)).symm_apply_eq.mpr (hR (t a) x h).symm
    rw [walk,hback,hS a b x ((le_max_right R S).trans_lt hx),hR (t b) x h]
  intro a b x
  obtain ⟨F,hF,e⟩ := ht
  obtain ⟨V,hV,G,hG,hg⟩ := u.property.smooth a b ((A.path i (t a)).symm x)
  let B := fun z : Parameters k × Parameters k × E n =>
    (z.1,z.2.1,(A.path i (F z.1)).symm z.2.2)
  have hb : ContDiff ℝ 1 B :=
    contDiff_fst.prodMk (contDiff_snd.fst.prodMk
      ((A.back i).comp ((hF.comp contDiff_fst).prodMk contDiff_snd.snd)))
  have hv : B ⁻¹' V ∈ 𝓝 (a.val,b.val,x) := by
    apply hb.continuous.continuousAt.preimage_mem_nhds
    change V ∈ 𝓝 (a.val,b.val,(A.path i (F a.val)).symm x)
    rw [e a]
    exact hV
  let D := fun z : Parameters k × Parameters k × E n => (F z.2.1,G (B z))
  have hd : ContDiffOn ℝ 1 D (B ⁻¹' V) :=
    (hF.comp contDiff_snd.fst).contDiffOn.prodMk
      (hG.comp hb.contDiffOn (fun _ hz => hz))
  refine ⟨B ⁻¹' V,hv,(fun q : ℝ × E n => A.path i q.1 q.2) ∘ D,
    (A.smooth i).comp_contDiffOn hd,?_⟩
  intro s r y hy
  change A.path i (F r.val) (G (s.val,r.val,(A.path i (F s.val)).symm y)) = _
  rw [hg s r _ hy,e r,e s]
  rfl

end HTFirst.Local
