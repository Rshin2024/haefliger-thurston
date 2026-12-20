import TransportPlots

/-!
# Simultaneous extension in both transport endpoints

A pointwise local extension in the target parameter, together with
the transport laws and the uniform support bound, is equivalent to
one smooth transport on an open parameter neighborhood. Both
variables and the spatial argument are joint variables of the same
smooth function, and the transport laws hold off the simplex too.
-/

noncomputable section
namespace SmoothTransport.Test
open HaefligerThurston
open scoped Topology ContDiff
open Set

variable {n k : ℕ}

def Joint (T : Data n k) : Prop :=
  ∃ (U : Set (Parameters k)) (R : ℝ)
    (G : Parameters k × Parameters k × E n → E n),
    IsOpen U ∧ (∀ t : Δ k, t.val ∈ U) ∧
    ContDiffOn ℝ ∞ G (U ×ˢ U ×ˢ univ) ∧
    (∀ a b : Δ k, ∀ x, G (a.val,b.val,x) = T a b x) ∧
    (∀ a ∈ U, ∀ x, G (a,a,x) = x) ∧
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ x, G (b,c,G (a,b,x)) = G (a,c,x)) ∧
    (∀ a ∈ U, ∀ b ∈ U, ∀ x, R < ‖x‖ → G (a,b,x) = x)

theorem joint_of_valid {T : Data n k} (h : Valid T) : Joint T := by
  obtain ⟨F,R,U,ho,hu,hf,hb,h₁,h₂⟩ := h.plot.extension
  let G := fun z : Parameters k × Parameters k × E n =>
    F z.2.1 • ((F z.1)⁻¹ • z.2.2)
  refine ⟨U,R,G,ho,fun t => hu t.property,?_,?_,?_,?_,?_⟩
  · let a := fun z : Parameters k × Parameters k × E n => (z.1,z.2.2)
    have sa : ContDiff ℝ ∞ a := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
    have sb : ContDiffOn ℝ ∞ (fun z => (F z.1)⁻¹ • z.2.2) (U ×ˢ U ×ˢ (univ : Set (E n))) :=
      h₂.comp sa.contDiffOn (fun _ hz => ⟨hz.1,hz.2.2⟩)
    have sc : ContDiffOn ℝ ∞ (fun z => z.2.1) (U ×ˢ U ×ˢ (univ : Set (E n))) :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    exact h₁.comp (sc.prodMk sb) (fun _ hz => ⟨hz.2.1,trivial⟩)
  · intro a b x
    change F b.val • ((F a.val)⁻¹ • x) = _
    erw [hf b,hf a]
    exact h.composition a (AffinePlot.last k) b x
  · intro a _ x
    exact smul_inv_smul _ _
  · intro a _ b _ c _ x
    change F c • ((F b)⁻¹ • (F b • ((F a)⁻¹ • x))) = _
    rw [inv_smul_smul]
  · intro a ha b hb' x hx
    change F b • ((F a)⁻¹ • x) = x
    have e : (F a)⁻¹ • x=x := (hb a ha).2 _ hx
    rw [e]
    exact (hb b hb').1 _ hx

theorem valid_of_joint {T : Data n k} (h : Joint T) : Valid T := by
  obtain ⟨U,R,G,ho,hu,hg,e,i,c,b⟩ := h
  refine ⟨fun a x => (e a a x).symm.trans (i _ (hu a) x),?_,
    ⟨R,fun a d x hx => (e a d x).symm.trans (b _ (hu a) _ (hu d) x hx)⟩,?_⟩
  · intro s t u x
    rw [←e,←e,←e]
    exact c _ (hu s) _ (hu t) _ (hu u) x
  · intro s t x
    let r := fun z : Parameters k × E n => (s.val,z)
    have hr : ContDiff ℝ ∞ r := contDiff_const.prodMk contDiff_id
    exact ⟨U ×ˢ univ,(ho.prod isOpen_univ).mem_nhds ⟨hu t,trivial⟩,G ∘ r,
      hg.comp hr.contDiffOn (fun _ hz => ⟨hu s,hz⟩),fun a y _ => e s a y⟩

theorem valid_iff_joint (T : Data n k) : Valid T ↔ Joint T :=
  ⟨joint_of_valid,valid_of_joint⟩

/-- One bound suffices for the supports of all nonzero terms. -/
theorem common_support (z : Chain n k) (h : Smooth z) :
    ∃ R : ℝ, ∀ T ∈ z.support, ∀ a b x, R < ‖x‖ → T a b x = x := by
  choose! r hr using fun T e => (h T e).support
  refine ⟨∑ T ∈ z.support, |r T|, ?_⟩
  intro T e a b x hx
  have le : |r T| ≤ ∑ u ∈ z.support, |r u| :=
    Finset.single_le_sum (f := fun u => |r u|) (fun _ _ => abs_nonneg _) e
  exact hr T e a b x (((le_abs_self _).trans le).trans_lt hx)

end SmoothTransport.Test
