import FourierVerticalObserved
/-!
# Ambient and physical estimates for the compact test for any finite family of directions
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

open FiniteSlot
variable [DecidableEq ι] [Nonempty ι] {x y : X.Entry a n}

variable {T : ℝ} {d₀ : X.allowed} {s : Finset X.allowed}

namespace Stage
variable (X : Stage ι I)
def inRadius (T : ℝ) := ‖(split X.reserved).symm.toContinuousLinearMap‖ *
    (T+‖offset X.anchor X.reserved‖) + T

def outRadius (T : ℝ) := ‖(split X.reserved).toContinuousLinearMap‖ * T +
    ‖offset X.anchor X.reserved‖ + T

omit [Nonempty ι] [DecidableEq ι] in
lemma in_le (h : 0≤T) : T≤X.inRadius T := le_add_of_nonneg_left (by positivity)

omit [Nonempty ι] [DecidableEq ι] in
lemma out_le (h : 0≤T) : T≤X.outRadius T := le_add_of_nonneg_left (by positivity)

omit [Nonempty ι] [DecidableEq ι] in
lemma in_norm (h : 0≤T) {x : Space ι} (e : ‖frame X.tag x‖≤T) : ‖x‖≤X.inRadius T := by
  have a : (split X.reserved).symm (frame X.tag x-offset X.anchor X.reserved)=x := by
    change (frame X.tag).symm (frame X.tag x)=_
    exact Equiv.symm_apply_apply ..
  rw [←a]
  exact ((split X.reserved).symm.toContinuousLinearMap.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add e le_rfl)) (norm_nonneg _)).trans
      (le_add_of_nonneg_right h))

omit [Nonempty ι] [DecidableEq ι] in
lemma out_norm (h : 0≤T) {x : Space ι} (e : ‖x‖≤T) : ‖frame X.tag x‖≤X.outRadius T :=
  (norm_add_le (split X.reserved x) (offset X.anchor X.reserved)).trans
    ((add_le_add (((split X.reserved).toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left e (norm_nonneg _))) le_rfl).trans (le_add_of_nonneg_right h))

omit [Nonempty ι] in
lemma first_coordinate (d : X.allowed) (i : I) (z : Space ι) :
    ‖((X.coordinates d).e i (frame X.tag z)).1‖=|⟪(d.val.axis i).vector,z⟫| := by
  rw [Real.norm_eq_abs]
  exact congrArg abs (Slot.Boxes.observe d.val i X.index X.anchor z)

end Stage

def Zone (X : Stage ι I) (v : X.allowed) (s : Finset X.allowed)
    (W : Witness a) (T δ : ℝ) (i : I) (z : Space ι) :=
  ‖z‖≤T ∧ Deep X δ z ∧ ∃ d : X.allowed, (d=v ∨ d∈s) ∧
    |⟪(d.val.axis i).vector,z⟫|≤exp (-W.val i)*T

def Narrow (v : X.allowed) (s : Finset X.allowed) (x y : X.Entry a n) :=
  Physical (X:=(X.model a)) ((X.cells.layers X.coordinates v a).patch s).area x.germ y.germ

lemma Narrow.give (e : Narrow d₀ s x y) :
    ∃ (W : Witness a) (T δ : ℝ), 0≤T ∧ 0<δ ∧ ∀ᶠ i in cofinite, ∀ t z,
      (x.slot i).val t z ≠ (y.slot i).val t z → Zone X d₀ s W T δ i z := by
  obtain ⟨W,r,hr,h⟩ := Slot.Boxes.compare (X:=x.germ) (Y:=y.germ)
    (F:=x.slot) (G:=y.slot) (σ:=X.tag) (β:=a) x.rep y.rep e
  let T := r+1
  let δ := X.cells.floor*exp (-r)
  have b : 0≤T := by unfold T;positivity
  have d : 0<δ := mul_pos X.cells.positive (exp_pos _)
  refine ⟨W,X.inRadius T,δ/4,b.trans (X.in_le b),by positivity,?_⟩
  filter_upwards [h] with i k
  intro t z u
  have m := X.cells.inner X.coordinates d₀ (room_bound I X.tag) X.centered s W hr i (k t z u)
  have w : z∈region X.tag T δ := ⟨m.1,m.2.1⟩
  refine ⟨X.in_norm b w.1,Deep.from_inner w d,?_⟩
  have l := mul_le_mul_of_nonneg_left (X.in_le b) (exp_pos (-W.val i)).le
  rcases m.2.2 with q|⟨v,hv,q⟩
  · exact ⟨d₀,Or.inl rfl,((X.first_coordinate _ _ _).symm.le.trans q).trans l⟩
  exact ⟨v,Or.inr hv,((X.first_coordinate _ _ _).symm.le.trans q).trans l⟩


end HaefligerThurston.Fourier.Vertical
