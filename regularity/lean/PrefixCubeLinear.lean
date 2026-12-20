import PrefixCube
/-!
# Fourier coefficients and linear operations on actual fields
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L δ : ℝ} {F G : Field ι}

omit [DecidableEq ι] in
lemma modes_zero (i : ι) (k : ι → ℤ) : modes 0 i k = 0 := by
  simp [modes,coeff,Lift.coefficient,col_apply]

omit [DecidableEq ι] in
lemma modes_sub (hf : Continuous F) (hg : Continuous G) (i : ι) (k : ι → ℤ) :
    modes (F-G) i k = modes F i k - modes G i k := by
  have a := Blend.integrable ((char_smooth (-freq k)).continuous.mul (col_cont hf i))
  have b := Blend.integrable ((char_smooth (-freq k)).continuous.mul (col_cont hg i))
  have e (x : Space ι) : col (F-G) i x = col F i x - col G i x := map_sub (cproj i) _ _
  simp only [modes,coeff,Lift.coefficient,e,mul_sub]
  exact integral_sub a b

omit [DecidableEq ι] in
lemma modes_add (hf : Continuous F) (hg : Continuous G) (i : ι) (k : ι → ℤ) :
    modes (F+G) i k = modes F i k + modes G i k := by
  have a := Blend.integrable ((char_smooth (-freq k)).continuous.mul (col_cont hf i))
  have b := Blend.integrable ((char_smooth (-freq k)).continuous.mul (col_cont hg i))
  have e (x : Space ι) : col (F+G) i x = col F i x + col G i x := map_add (cproj i) _ _
  simp only [modes,coeff,Lift.coefficient,e,mul_add]
  exact integral_add a b

omit [DecidableEq ι] in
lemma modes_scale (c : ℝ) (F : Field ι) (i : ι) (k : ι → ℤ) :
    modes (c • F) i k = c • modes F i k := by
  have e : col (c • F) i = fun x => (c:ℂ)*col F i x := funext fun x => by
    change cproj i (c • F x) = _
    rw [map_smul,Complex.real_smul];rfl
  rw [modes,modes,e,coeff_mul,Complex.real_smul]

omit [DecidableEq ι] in
lemma modes_sum {α : Type} (s : Finset α) (v : α → Field ι)
    (hv : ∀ a ∈ s, Continuous (v a)) (i : ι) (k : ι → ℤ) :
    modes (∑ a ∈ s, v a) i k = ∑ a ∈ s, modes (v a) i k := by
  have e : col (∑ a ∈ s, v a) i = fun x => ∑ a ∈ s, col (v a) i x := by
    funext x
    change cproj i ((∑ a ∈ s, v a) x) = _
    rw [Finset.sum_apply,map_sum];rfl
  rw [modes,e]
  exact coeff_sum s (fun a => col (v a) i) (fun a ha => col_cont (hv a ha) i) k

lemma modes_bound (h : Small δ F) (i : ι) (k : ι → ℤ) : ‖modes F i k‖ ≤ δ := by
  have he (x) : ‖col F i x‖ ≤ δ := by
    rw [col_apply,Complex.norm_real];exact (PiLp.norm_apply_le _ _).trans (h x)
  apply (coeff_bound he k).trans
  change δ * volume.real (Blend.cell ι) ≤ _
  rw [Blend.volume_one,mul_one]

omit [DecidableEq ι] in
lemma Cube.zero (ι : Type) [Fintype ι] (L : ℝ) : Cube L (0:Field ι) :=
  ⟨Regular.zero ι,fun i k _ => modes_zero i k⟩

omit [DecidableEq ι] in
lemma Cube.sub (h : Cube L F) (g : Cube L G) : Cube L (F-G) := by
  refine ⟨⟨h.smooth.sub g.smooth,fun v x => congrArg₂ (· - ·) (h.per v x) (g.per v x)⟩,?_⟩
  intro i k hk
  rw [modes_sub h.smooth.continuous g.smooth.continuous,h.vanish i k hk,g.vanish i k hk,sub_self]

lemma select_modes (L : ℝ) (F : Field ι) (i : ι) (k : ι → ℤ) :
    modes (select L F) i k = if k ∈ box ι L then modes F i k else 0 :=
  modes_synth (modes_real F) _ _ _

lemma select_sub (hl : 0 ≤ L) (hf : Continuous F) (hg : Continuous G) :
    select L (F-G) = select L F - select L G := by
  have u := select_cube hl F
  have v := select_cube hl G
  apply (select_cube hl _).toRegular.ext (u.sub v).toRegular
  intro i k
  rw [modes_sub u.smooth.continuous v.smooth.continuous,select_modes,select_modes,select_modes,
    modes_sub hf hg]
  split <;> simp

lemma select_mon (L : ℝ) (h : Small δ F) (i : ι) (k : ι → ℤ) :
    ‖modes (select L F) i k‖ ≤ δ := by
  rw [select_modes]
  split
  · exact modes_bound h i k
  · rw [norm_zero];exact h.nn

end HaefligerThurston.Prefix.Torus
