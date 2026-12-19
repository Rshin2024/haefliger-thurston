import SharpCompare

/-! The two obstructions need just one coefficient with nonzero square.
The first test pair is f∂ᵢ, xⱼf∂ᵢ, i≠j. The second uses j=i. -/
namespace HaefligerThurston.Sharp
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  (C : Chart ι A) {f : A}

omit [Fintype ι] in
lemma coord_field (i j : ι) (g : A) :
    C.coord j • axis i g = axis i (C.coord j * g) := by
  funext l; simp [axis,mul_ite]

lemma test_br (i j : ι) (g : A) :
    vfBracket C (axis i g) (C.coord j • axis i g) =
       if i=j then axis i (g*g) else 0 := by
  rw [coord_field,bracket_axis,←axis_sub,Derivation.leibniz,C.onCoord]
  by_cases e : i=j
  · simp only [e,ite_true,smul_eq_mul,mul_one]
    congr 1;ring
  · simp only [e,ite_false,smul_eq_mul,mul_zero,add_zero]
    rw [show g * (C.coord j * C.d i g) - C.coord j * g * C.d i g = 0 from by ring,axis_zero]

omit [Fintype ι] in
lemma no_scalar (h : f*f ≠ 0) (j : ι) (r : ℚ) : r • f ≠ C.coord j * f := by
  intro he
  have hd := congrArg (C.d j) he
  simp [Derivation.leibniz,C.onCoord] at hd
  have hd' := congrArg (fun x => x * f) hd
  change (r • C.d j f) * f = _ at hd'
  rw [smul_mul_assoc,←mul_smul_comm,he] at hd'
  apply h
  calc
    _ = (C.coord j * C.d j f + f)*f - C.d j f*(C.coord j*f) := by ring
    _ = 0 := sub_eq_zero.mpr hd'.symm

omit [Fintype ι] in
lemma independent (h : f*f ≠ 0) (i j : ι) :
    LinearIndependent ℚ ![C.coord j • axis i f,axis i f] := by
  rw [linearIndependent_fin2]
  constructor
  · intro he
    have hz : f = 0 := by simpa [axis] using congrFun he i
    exact h (by rw [hz,zero_mul])
  · intro r he
    apply no_scalar C h j r
    simpa [axis] using congrFun he i

end
end HaefligerThurston.Sharp
