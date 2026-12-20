import FourierVerticalGuard
/-!
# Characterizing actual tail readings by uniform collars and one rapid witness
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I} {F G : Map ι I n} {W : Witness a}

def Vanishes (a : Weight I) (F : Map ι I n) :=
  ∃ W : Witness a, Extension W (fun i t z => F i t z-z)

lemma Vanishes.small (h : Vanishes a F) (e : 0<δ) :
    ∀ᶠ i in cofinite, ∀ t z, ‖F i t z-z‖≤δ := by
  obtain ⟨_,U,b,p⟩ := h
  filter_upwards [p,b.small 0 e] with i a k
  intro t z
  rw [←a];exact (k _).value

variable [DecidableEq ι] {D : I→FinPlot ι n} {x : (X.model a).Plot n}

lemma rapid (p : represent x D) : Vanishes a (fun i => (D i).val) := by
  obtain ⟨w,f,h,e⟩ := SmoothFamily.represents (p:=fun t => (x.val t).val) x.good
  obtain ⟨U,b,k⟩ := unchart (σ:=X.tag) e
  refine ⟨w,U,b,?_⟩
  filter_upwards [k,Represents.uniform p h] with i a v
  intro t z
  rw [a,←v t]
  change (frame X.tag).symm (observation X.tag ((D i).val t) (frame X.tag z))-z=_
  rw [value_at,Equiv.symm_apply_apply]

lemma Guard.paired (h : Guard X F) (t : Choice I n) :
    ThinArray.Paired (Slot.Boxes.tests I X.tag) (fun i => observation X.tag (F i (t i))) := by
  obtain ⟨ε,hε,p⟩ := h
  let b := ‖(split X.reserved).symm.toContinuousLinearMap‖
  have hb : 0≤b := norm_nonneg _
  refine ⟨ε/(b+1),by positivity,?_⟩
  filter_upwards [p] with i hi
  intro x v hx z hz
  obtain ⟨j,m,rfl,e⟩ := X.test hx
  apply step_fit
  have g : ‖(frame X.tag).symm z-(frame X.tag).symm x‖≤ε := by
    rw [←dist_eq_norm]
    apply (distance X.anchor _ _ _).trans
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (dist_nonneg (x:=z) (y:=x))).trans ((lt_div_iff₀' (by positivity : 0<b+1)).mp hz).le
  have u := hi (t i) _ j.property _ (e.near g) m
  dsimp only at u
  rw [sub_eq_iff_eq_add] at u
  exact u.trans (by rw [←add_assoc,sub_add_cancel];rfl)

lemma Guard.prepare (h : Guard X F)
    (b : Extension W (fun i t z => F i t z-z)) (t : Choice I n) :
    ∃ g : (X.model a).val, Describes g.val (fun i z => observation X.tag (F i (t i)) z) := by
  obtain ⟨g,v⟩ := ThinArray.Slit.observe (Slot.Boxes.joint X.anchor X.reserved b) t
  have p : g∈ThinArray.periodic a (Slot.Boxes.tests I X.tag) := by
    apply (raw_periodic _).mpr
    apply (h.paired t).congr
    filter_upwards [v] with i e
    exact Equiv.ext (fun z => (e z).symm)
  exact ⟨⟨_,p⟩,v⟩

theorem Guard.germ (h : Guard X F) (b : Vanishes a F)
    (v : ∀ i, FiniteSlot.Valid (F i)) :
    ∃ x : (X.model a).Plot n, represent x (fun i => FiniteSlot.Plot.normalize _ (v i)) := by
  obtain ⟨W,e⟩ := b
  choose q r using h.prepare e
  have g : (X.model a).observations.accepts n q := by
    refine ⟨W,_,Slot.Boxes.joint X.anchor X.reserved e,fun t => (r t).congr ?_⟩
    exact Eventually.of_forall (fun i z => (add_sub_cancel _ _).symm)
  refine ⟨Observations.Label.basedAt _ _ g,fun t => ?_⟩
  let t₀ : Choice I n := fun _ => AffinePlot.last n
  let p := (q t₀).val
  have u : Describes p⁻¹ (fun i z => (observation X.tag (F i (AffinePlot.last n)))⁻¹ z) := by
    filter_upwards [raw_inv p,r t₀] with i hi d
    intro z
    have w : ThinArray.Slit.raw p i=observation X.tag (F i (AffinePlot.last n)) := Equiv.ext d
    rw [hi,Pi.inv_apply,w]
  apply ((r t).mul u).congr
  filter_upwards with i
  intro z
  change Slot.Boxes.act X.anchor X.reserved (F i (t i))
      ((Slot.Boxes.act X.anchor X.reserved (F i (AffinePlot.last n)))⁻¹ z) =
    Slot.Boxes.act X.anchor X.reserved (F i (t i)*(F i (AffinePlot.last n))⁻¹) z
  rw [Slot.Boxes.act_mul,Slot.Boxes.act_inv];rfl


end HaefligerThurston.Fourier.Vertical
