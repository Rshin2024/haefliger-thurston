import FiniteCritical.ComponentActors
import FiniteCritical.CalculusCompressWord

/-!
# Moving arbitrary bounded supports inside a wandering ball

The compact squeezing map is used on its support only. Commuting it
with an isotopic displacer gives a map in the identity component with
the same values there, independently of the squeezing map's component.
-/

noncomputable section
namespace Critical.Component

open Equiv Metric Set
open scoped commutatorElement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R ρ : ℝ} {r : ℕ} {v : E}

theorem exists_wandering {g : component E r} (hg : g ≠ 1) :
    ∃ (v : E) (ρ : ℝ), 0 < ρ ∧ 2*ρ < ‖v‖ ∧ Disjoint (g.val '' ball v ρ) (ball v ρ) := by
  have h : ∃ x : E, g.val x ≠ x := by
    by_contra! he
    exact hg (Subtype.ext (Perm.ext he))
  obtain ⟨v,hv,hm⟩ : ∃ v : E, v ≠ 0 ∧ g.val v ≠ v := by
    obtain ⟨x,hx⟩ := h
    by_cases e : x = 0
    · subst x
      exact ⟨g.val 0,hx,fun k => hx (g.val.injective k)⟩
    · exact ⟨x,e,hx⟩
  let d := dist (g.val v) v
  have hd : 0 < d := dist_pos.mpr hm
  have hc : ContinuousAt g.val v := (component_regular g).1.continuous.continuousAt
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousAt_iff.mp hc (d/2) (by positivity)
  have hv' := norm_pos_iff.mpr hv
  let ρ := min δ (min (d/2) (‖v‖/3))
  have h₀ : 0 < ρ := by unfold ρ; positivity
  have h₁ : ρ ≤ δ := min_le_left _ _
  have h₂ : ρ ≤ d/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : ρ ≤ ‖v‖/3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨v,ρ,h₀,by linarith,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ hy
  have hx' := hc' ((mem_ball.mp hx).trans_le h₁)
  have hy' := (mem_ball.mp hy).trans_le h₂
  have ht := dist_triangle (g.val v) (g.val x) v
  rw [dist_comm (g.val v) (g.val x)] at ht
  change d ≤ _ at ht
  linarith

variable [Nontrivial E]

theorem component_nontrivial (hr : 1 ≤ r) : Nontrivial (component E r) := by
  obtain ⟨T,_,hT,hd⟩ := exists_displacer_component (E:=E) r hr 1 zero_le_one
  refine ⟨⟨⟨T,hT⟩,1,?_⟩⟩
  intro e
  have h : T = 1 := congrArg Subtype.val e
  have hz : (0:E) ∈ closedBall (0:E) 1 := mem_closedBall_self zero_le_one
  exact Set.disjoint_left.mp hd ⟨0,hz,by rw [h]; rfl⟩ hz

/-- Replace the actor on its own ball by an element of the component. -/
theorem realize_actor (hr : 1 ≤ r) {g : Perm E} (hg : Actor R g) (hR : 0 ≤ R) :
    ∃ k : component E r, ∀ x ∈ closedBall (0:E) R, k.val x = g x := by
  obtain ⟨T,_,hT,hd⟩ := exists_displacer_component (E:=E) r hr R hR
  refine ⟨⟨⁅g,T⁆,comm_mem_actor hg hT⟩,?_⟩
  intro x hx
  have hf := Word.conj_supported hg.supp.inv T x (Set.disjoint_left.mp hd.symm hx)
  change ⁅g,T⁆ x = g x
  rw [commutatorElement_def,show g*T*g⁻¹*T⁻¹ = g*(T*g⁻¹*T⁻¹) by simp only [mul_assoc],
    Perm.mul_apply,hf]

theorem translate_ball (hr : 1 ≤ r) (hρ : 0 ≤ ρ) (hv : 2*ρ < ‖v‖) :
    ∃ k : component E r, ∀ x ∈ closedBall (0:E) ρ, k.val x = x+v := by
  obtain ⟨K,hK,h⟩ := Word.travel_family r hρ hv
  obtain ⟨m,hm⟩ := exists_nat_gt K
  obtain ⟨t,ht,_,_,hs⟩ := h m hm.le
  have hm' := lt_of_le_of_lt (zero_le_one.trans hK) hm
  have hmem := small_mem hr hs ((div_lt_one hm').mpr hm)
  refine ⟨⟨t⁻¹ ^ m, (component E r).pow_mem hmem m⟩,?_⟩
  intro x hx
  have e : Word.offset v m m = v := by simp [Word.offset,smul_smul,hm'.ne']
  exact (ht.act le_rfl x hx).trans (congrArg (x + ·) e)

theorem move_ball (hr : 1 ≤ r) (R : ℝ) (hρ : 0 < ρ) (hv : 2*ρ < ‖v‖) :
    ∃ k : component E r, MapsTo k.val (closedBall (0:E) R) (ball v ρ) := by
  obtain ⟨p,hp,_,_,hm⟩ := Calculus.relativeCompression E R (half_pos hρ) (half_lt_self hρ)
  have ha : Actor (max R 1 + 1) (p 1) :=
    ⟨fun x hx => hp.outside _ _ (by simpa [mem_closedBall] using hx),hp.regular _,hp.back _⟩
  obtain ⟨a,he⟩ := realize_actor hr ha (by linarith [le_max_right R (1:ℝ)])
  obtain ⟨b,hb⟩ := translate_ball hr hρ.le hv
  refine ⟨b*a,?_⟩
  intro x hx
  have hk : a.val x ∈ ball (0:E) ρ := by
    rw [he x (closedBall_subset_closedBall (by linarith [le_max_left R (1:ℝ)]) hx)]
    exact hm hx
  change b.val (a.val x) ∈ ball v ρ
  rw [hb _ (ball_subset_closedBall hk), mem_ball, dist_eq_norm,add_sub_cancel_right]
  exact mem_ball_zero_iff.mp hk

end Critical.Component
