import FiniteSlotCompact

/-!
# Compact support on the simplex gives a genuine compact plot

One can first extend the maps smoothly with a spatial cutoff and
ignore invertibility away from the simplex. Near each parameter on
the simplex, compose with that slice's inverse and use the uniform
perturbation theorem. The resulting open set is all that is needed.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Rapid Set Metric Topology Filter
open AffinePlot (Point Param domain Admits Varies Regular)
open scoped ContDiff

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {t : P} {r : ℝ} {n : ℕ}

def realizes (F : P → E → E) := {p | ∃ g : Diff E, ∀ x, g • x = F p x}

theorem open_realizes {F : P → E → E} (h : ContDiff ℝ ∞ (Function.uncurry F))
    (hk : ∀ p x, r < ‖x‖ → F p x = x) : IsOpen (realizes F) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨g,hg⟩
  let u : P → E → E := fun p z => F p (g⁻¹ • z) - z
  have hc : ContDiff ℝ ∞ (Function.uncurry u) :=
    (h.comp (contDiff_fst.prodMk ((smooth g⁻¹).comp contDiff_snd))).sub contDiff_snd
  have hb : Inside g.val r := fun z hz => (hg z).trans (hk q z hz)
  have hs (p : P) (_ : p ∈ univ) (z : E) (hz : r < ‖z‖) : u p z = 0 := by
    have e : g⁻¹ • z = z := hb.inv z hz
    unfold u; rw [e,hk p z hz,sub_self]
  have he : u q = 0 := by
    funext z
    dsimp [u]
    rw [← hg,smul_inv_smul,sub_self]
  have hd (p : P) (hp : p ∈ ({q} : Set P)) (x : E) : ‖fderiv ℝ (u p) x‖ ≤ 1/4 := by
    obtain rfl : p = q := hp
    rw [he,fderiv_zero,Pi.zero_apply,norm_zero]
    norm_num
  obtain ⟨W,ho,hw,_,hb⟩ := AffinePlot.small_neighborhood isOpen_univ (isCompact_singleton (x:=q))
    (subset_univ _) hs (fun _ _ => hc.contDiffAt) hd
  apply mem_of_superset (ho.mem_nhds (hw (mem_singleton q)))
  intro p hp
  obtain ⟨v,_,hv⟩ := AffinePlot.single_shift
    (AffinePlot.slice_smooth (u:=u) (p:=p) (fun _ => hc.contDiffAt)) (hs p (mem_univ _)) (hb p hp)
  refine ⟨v*g,?_⟩
  intro z
  rw [mul_smul,hv]
  dsimp [u]
  rw [inv_smul_smul,add_sub_cancel]

theorem admit_function {f : Point n → Diff E} {F : Param n → E → E}
    (h : ContDiff ℝ ∞ (Function.uncurry F)) (hk : ∀ p x, r < ‖x‖ → F p x = x)
    (he : ∀ t : Point n, ∀ x, f t • x = F t.val x) : Admits f := by
  classical
  have hu : domain n ⊆ realizes F := fun p hp => ⟨f ⟨p,hp⟩,he ⟨p,hp⟩⟩
  have ho := open_realizes h hk
  have e (p) : ∃ g : Diff E, p ∈ realizes F → ∀ x, g • x = F p x := by
    by_cases hp : p ∈ realizes F
    · exact ⟨hp.choose,fun _ => hp.choose_spec⟩
    exact ⟨1,fun h => (hp h).elim⟩
  choose G hG using e
  refine ⟨G,⟨r,_,ho,hu,fun p hp x hx => (hG p hp x).trans (hk p x hx),?_⟩,?_⟩
  · intro z hz
    apply (h.contDiffAt (x:=z)).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt (x:=z) (ho.mem_nhds hz)] with w hw
    exact hG _ hw _
  intro t
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
  intro x
  exact (hG _ (hu t.property) x).trans (he t x).symm

theorem ordinary_of_valid {x : Plot E n} (hx : ∀ t, Inside (x.val t) r) :
    ∃ y : AffinePlot.Plot E n, ofCompact y = x := by
  let f (t : Point n) : Diff E :=
    ⟨x.val t,x.valid.smooth t,x.valid.inv.smooth t,r,hx t⟩
  obtain ⟨F,hF,hv⟩ := x.valid
  obtain ⟨χ,dχ,_,h₁,h₀⟩ := cutoff (isClosed_closedBall (x:=(0:E)) (ε:=r))
    (isOpen_ball (x:=(0:E)) (ε:=r+1)) (closedBall_subset_ball (by linarith))
  let G := fun (p : Param n) (z : E) => z + χ z • (F p z - z)
  have dg : ContDiff ℝ ∞ (Function.uncurry G) :=
    contDiff_snd.add ((dχ.comp contDiff_snd).smul (hF.smooth.sub contDiff_snd))
  have eg (p : Param n) (z : E) (hz : r+1 < ‖z‖) : G p z = z := by
    simp only [G,h₀ z (by simpa [mem_ball_zero_iff] using hz.le),zero_smul,add_zero]
  have hg (t : Point n) (z : E) : f t • z = G t.val z := by
    change x.val t z = z + χ z • (F t.val z - z)
    rw [hv]
    by_cases e : r < ‖z‖
    · rw [hx t z e,sub_self,smul_zero,add_zero]
    rw [h₁ z (mem_closedBall_zero_iff.mpr (not_lt.mp e)),one_smul,add_sub_cancel]
  exact ⟨⟨f,admit_function dg eg hg,Subtype.ext x.based⟩,Plot.ext (fun _ => rfl)⟩

end HaefligerThurston.FiniteSlot
