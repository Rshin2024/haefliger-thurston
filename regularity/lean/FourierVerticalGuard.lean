import FourierVerticalTests
/-!
# A positive common collar in the physical coordinates of every admissible germ
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I} {z x y : Space ι} {i j : ι}

open Graph
variable [DecidableEq ι]

omit [DecidableEq ι] in
lemma clip {u t : ℝ} (d : 0≤δ) (b : 0≤ε) (e : |u-t|≤δ+ε) :
    ∃ v : ℝ, |v|≤ε ∧ |u+v-t|≤δ := by
  rcases lt_or_ge (u-t) (-δ) with h|h
  · exact ⟨t-δ-u,by rw [abs_le];constructor <;> linarith [abs_le.mp e],
      by rw [abs_le];constructor <;> linarith⟩
  rcases lt_or_ge δ (u-t) with r|r
  · exact ⟨t+δ-u,by rw [abs_le];constructor <;> linarith [abs_le.mp e],
      by rw [abs_le];constructor <;> linarith⟩
  exact ⟨0,by simpa using b,by rw [add_zero];exact abs_le.mpr ⟨h,r⟩⟩

lemma hit.nearest (b : 0≤ε) (e : hit X j (X.gap+ε) x) :
    ∃ y, hit X j X.gap y ∧ ‖x-y‖≤ε := by
  obtain ⟨k,u,t,a,h⟩ := e
  obtain ⟨v,l,w⟩ := clip X.gap_pos.le b h
  let y : Space ι := x+PiLp.single 2 j v
  have d : y j=x j+v := by simp [y]
  refine ⟨y,⟨k,u,t+v,?_,w⟩,?_⟩
  · change circle t=circle (x j) at a
    change circle (t+v)=circle (y j)
    rw [d,circle,circle,AddCircle.coe_add,AddCircle.coe_add]
    exact congrArg (·+(v:UnitAddCircle)) a
  · rw [norm_sub_rev]
    unfold y
    rw [add_sub_cancel_left,PiLp.norm_single,Real.norm_eq_abs]
    exact l

def Guard (X : Stage ι I) (F : Map ι I n) :=
  ∃ ε : ℝ, 0<ε ∧ ∀ᶠ i in cofinite, ∀ t, Deckwise X (X.gap+ε) (fun z => F i t z-z)

omit [DecidableEq ι] in
lemma frame_dist (X : Stage ι I) (x y : Space ι) : dist (frame X.tag x) (frame X.tag y) ≤
    ‖(split X.reserved).toContinuousLinearMap‖ * ‖x-y‖ := by
  rw [dist_eq_norm]
  change ‖(split X.reserved x+offset X.anchor X.reserved)-
    (split X.reserved y+offset X.anchor X.reserved)‖≤_
  rw [add_sub_add_right_eq_sub,←map_sub]
  exact (split X.reserved).toContinuousLinearMap.le_opNorm _

omit [DecidableEq ι] in
lemma from_step (X : Stage ι I) {g : Equiv.Perm (Space ι)} {v z : Space ι}
    (e : observation X.tag g (frame X.tag z+split X.reserved v) =
      observation X.tag g (frame X.tag z)+split X.reserved v) :
    g (z+v)-(z+v)=g z-z := by
  have h (x) : frame X.tag x+split X.reserved v=frame X.tag (x+v) := (result _ _ _ _).symm
  rw [h,value_at,value_at,h] at e
  rw [(frame X.tag).injective e,add_sub_add_right_eq_sub]

lemma guard {F : I→FinPlot ι n} {x : (X.model a).Plot n}
    (p : represent x F) : Guard X (fun i => (F i).val) := by
  obtain ⟨δ,hδ,b⟩ := Represents.paired (p:=fun t => (x.val t).val) p
    (C:=Slot.Boxes.tests I X.tag) (fun t => (x.val t).property)
  let L := ‖(split X.reserved).toContinuousLinearMap‖
  have hl : 0≤L := norm_nonneg _
  let ε := δ/(L+1)
  have h : 0<ε := div_pos hδ (by positivity)
  refine ⟨ε,h,?_⟩
  filter_upwards [b] with i hi
  intro t j hj z hz l
  obtain ⟨y,a,k⟩ := hit.nearest h.le hz
  have u := match_step i (a.line hj l)
  rw [add_sub_cancel_left] at u
  apply from_step X (hi t _ _ u (frame X.tag z) _)
  apply (frame_dist X _ _).trans_lt
  calc
    L*‖z-y‖ ≤ L*ε := mul_le_mul_of_nonneg_left k hl
    _ < (L+1)*ε := mul_lt_mul_of_pos_right (lt_add_one _) h
    _ = δ := mul_div_cancel₀ δ (by positivity)


end HaefligerThurston.Fourier.Vertical
