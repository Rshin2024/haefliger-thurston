import FourierVerticalRelay
/-!
# Smooth scalar patches at the two ends of a sheet change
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

def trim (j : ι) (c ρ : ℝ) (x : Space ι) :=
  1-(button c (ρ/2) (project x j)).val

omit [Fintype ι] in
lemma trim_one {c : ℝ} (e : ¬collar c ρ (circle (x j))) : trim j c ρ x=1 := by
  have b : ¬collar c (2*(ρ/2)) (project x j) := by rw [mul_div_cancel₀ _ (by norm_num)];exact e
  rw [trim,button,dite_eq_right b];exact sub_zero _

omit [Fintype ι] in
lemma trim_zero {c : ℝ} (h : 0<ρ) (b : ρ≤1/4) (e : collar c (ρ/2) (circle (x j))) :
    trim j c ρ x=0 := by
  obtain ⟨s,a,u⟩ := e
  change 1-(button c (ρ/2) (circle (x j))).val=0
  rw [←a,formula (_root_.half_pos h) (by linarith) (u.trans_lt (by linarith)),
    cut_one (_root_.half_pos h) u,sub_self]

lemma trim_smooth (j : ι) (c : ℝ) (h : 0<ρ) (b : ρ≤1/4) :
    ContDiff ℝ ∞ (trim j c ρ) :=
  contDiff_const.sub (smooth_weight j c (_root_.half_pos h) (by linarith))

def gate (X Y : Stage ι I) (j : ι) (ρ : ℝ) := trim j (X.anchor j) ρ * trim j (Y.anchor j) ρ

lemma gate_smooth (X Y : Stage ι I) (j : ι) (h : 0<ρ) (b : ρ≤1/4) :
    ContDiff ℝ ∞ (gate X Y j ρ) :=
  (trim_smooth _ _ h b).mul (trim_smooth _ _ h b)

lemma gate_bound (X Y : Stage ι I) (j : ι) (h : 0<ρ) (b : ρ≤1/4) :
    Rapid.BoundedJets (gate X Y j ρ) := by
  apply Tame.bounded_periodic (gate_smooth X Y j h b)
  intro v z
  simp only [gate,Pi.mul_apply,trim,project_deck]

lemma gate_one (h : Link X Y) (e : ¬hit X j ρ x) : gate X Y j ρ x=1 := by
  have c : ¬collar (X.anchor j) ρ (circle (x j)) := fun a => e (hit.first a)
  have d : ¬collar (Y.anchor j) ρ (circle (x j)) :=
    fun a => e ((hit.first (X:=Y) (j:=j) (z:=x) a).left h)
  rw [gate,Pi.mul_apply,trim_one c,trim_one d,one_mul]

lemma gate_jump (X Y : Stage ι I) (j : ι) (h : 0<ρ) (b : ρ≤1/4)
    (e : jump X Y x j≠jump X Y y j) (k : ‖y-x‖≤ρ/2) : gate X Y j ρ y=0 := by
  have a : |y j-x j|≤ρ/2 := by
    rw [←Real.norm_eq_abs];exact (PiLp.norm_apply_le (y-x) j).trans k
  rw [gate,Pi.mul_apply]
  by_cases u : Sheet.index X.anchor x j=Sheet.index X.anchor y j
  · have v : Sheet.index Y.anchor x j≠Sheet.index Y.anchor y j := fun v =>
      e (congrArg₂ (·-·) v u)
    rw [trim_zero h b (Sheet.near_coordinate v a),mul_zero]
  · rw [trim_zero h b (Sheet.near_coordinate u a),zero_mul]


end HaefligerThurston.Fourier.Vertical
