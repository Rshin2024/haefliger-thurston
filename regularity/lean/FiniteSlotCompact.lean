import FiniteSlotTravel

/-!
# Forgetting compact support on an ordinary smooth plot

The reparameterization is the identity on the simplex and is constant
beyond a fixed ball, while taking all parameters into the smooth
neighborhood. Both displacements then have the required global bounds.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Rapid Set Filter Metric Topology
open AffinePlot (Point Param last domain)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {f : Point n → Diff E}

lemma tame_parameter {U : Set (Param n)} (h : IsOpen U) (e : domain n ⊆ U) :
    ∃ p : Param n → Param n, ContDiff ℝ ∞ p ∧ (∀ t, p t ∈ U) ∧
      (∀ t ∈ domain n, p t = t) ∧ ∀ t, 2 < ‖t‖ → p t = (last n).val := by
  let χ := ThinArray.parameterCut n
  let r := fun t => χ t • t + (1-χ t) • (last n).val
  have dr : ContDiff ℝ ∞ r :=
    (χ.contDiff.smul contDiff_id).add ((contDiff_const.sub χ.contDiff).smul contDiff_const)
  obtain ⟨p,dp,hp,kp⟩ := reduce_simplex h e
  refine ⟨p ∘ r,dp.comp dr,fun _ => hp _,?_,?_⟩
  · intro t ht
    have he : χ t = 1 := ThinArray.parameterCut_one (⟨t,ht⟩:Point n)
    simp only [Function.comp_apply,r,he,one_smul,sub_self,zero_smul,add_zero,kp t ht]
  intro t ht
  have he : χ t = 0 := χ.zero_of_le_dist (by rw [dist_zero_right];exact ht.le)
  simp only [Function.comp_apply,r,he,zero_smul,sub_zero,one_smul,zero_add,kp _ (last n).property]

lemma bounded_compact {F : Param n → Diff E} {R : ℝ}
    (h : ContDiff ℝ ∞ (AffinePlot.applyFamily F))
    (hs : ∀ t, Inside (F t).val R) (ht : ∀ t, 2 < ‖t‖ → F t = 1) :
    Bounded (shift (fun t => (F t).val)) := by
  apply Bounded.compact (h.sub contDiff_snd)
  apply HasCompactSupport.intro ((isCompact_closedBall (0:Param n) 2).prod
    (isCompact_closedBall (0:E) R))
  rintro ⟨t,x⟩ hx
  apply sub_eq_zero.mpr
  change F t • x = x
  by_cases he : 2 < ‖t‖
  · rw [ht t he,one_smul]
  apply hs
  exact lt_of_not_ge fun hn => hx ⟨mem_closedBall_zero_iff.mpr (not_lt.mp he),
    mem_closedBall_zero_iff.mpr hn⟩

lemma based_admits (h : AffinePlot.Admits f) (he : f (last n) = 1) :
    Valid (fun t => (f t).val) := by
  obtain ⟨F,⟨R,U,ho,hu,hk,hd⟩,hf⟩ := h
  obtain ⟨p,dp,hp,kp,h₀⟩ := tame_parameter ho hu
  let Q := F ∘ p
  have hc : ContDiff ℝ ∞ (AffinePlot.applyFamily Q) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hd (p z.1,z.2) (hp _)).comp z ((dp.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  have hi : ContDiff ℝ ∞ (AffinePlot.applyFamily (fun t => (Q t)⁻¹)) := by
    rw [contDiff_iff_contDiffAt]
    exact fun z => AffinePlot.inverse_smooth (q:=z) (F:=Q) hc.contDiffAt
  have hs (t) : Inside (Q t).val R := hk _ (hp _)
  have ht (t) (h : 2 < ‖t‖) : Q t = 1 := by rw [show Q t = F (p t) from rfl,h₀ t h,hf,he]
  refine ⟨fun t => (Q t).val,⟨bounded_compact hc hs ht,bounded_compact hi (fun t =>
    (hs t).inv) (fun t h => by rw [ht t h,inv_one])⟩,?_⟩
  intro t
  change (F (p t.val)).val = _
  rw [kp _ t.property,hf]

lemma compact_constant (g : Diff E) :
    Valid (fun _ : Point n => g.val) := by
  have b (u : Diff E) : Bounded (move u) :=
    Bounded.of_size (smooth_move _) (fun k => ⟨_,gauge_size u k⟩)
  let L := ContinuousLinearMap.snd ℝ (Param n) E
  exact ⟨fun _ => g.val,⟨(b g).pre L,(b g⁻¹).pre L⟩,fun _ => rfl⟩

lemma of_admits (h : AffinePlot.Admits f) : Valid (fun t => (f t).val) := by
  let g := f (last n)
  have hq := h.right g⁻¹
  have he : (fun t => f t*g⁻¹) (last n) = 1 := mul_inv_cancel _
  have h₀ := (based_admits hq he).mul (compact_constant g)
  have eq : (fun t => (f t*g⁻¹).val) * (fun _ => g.val) = (fun t => (f t).val) := by
    funext t
    exact congrArg Subtype.val (inv_mul_cancel_right (f t) g)
  rw [eq] at h₀
  exact h₀

def ofCompact (x : AffinePlot.Plot E n) : Plot E n where
  val t := (x.val t).val
  valid := based_admits x.smooth x.based
  based := congrArg Subtype.val x.based

end HaefligerThurston.FiniteSlot
