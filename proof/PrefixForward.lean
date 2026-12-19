import PrefixRepresentative
/-!
# Real pushforward and exact conjugation of time-one negative flows
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate NNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L t A : ℝ}
  {F g : Field ι} {v : Space ι} (Y : Lift (standard ι))

def forward (F : Field ι) (x : Space ι) :=
  fderiv ℝ Y.h (Y.h.symm x) (F (Y.h.symm x))

def conjugate (g : Field ι) (x : Space ι) := Y.h (g (Y.h.symm x))

omit [DecidableEq ι] in
lemma forward_regular (h : Regular F) : Regular (forward Y F) := by
  constructor
  · exact ((Y.smooth.fderiv_right (m:=∞) (by simp)).comp Y.backward).clm_apply
      (h.smooth.comp Y.backward)
  · intro v x
    rw [forward,forward,Y.inverse_deck,Y.derivative_periodic v,h.per v]

omit [DecidableEq ι] in
lemma forward_inv (h : Invariant v F) (hy : Commutes v Y.h) : Invariant v (forward Y F) := by
  intro x
  have e : Y.h.symm (v+x) = v+Y.h.symm x := by
    apply Y.h.injective;rw [Homeomorph.apply_symm_apply,hy,Homeomorph.apply_symm_apply]
  rw [forward,forward,e,Y.derivative_eq hy,h]

omit [DecidableEq ι] in
lemma forward_low (ha : 0≤A) (hy : ∀ x, ‖fderiv ℝ Y.h x‖ ≤ A) (hf : Small L F) :
    Small (A*L) (forward Y F) := by
  intro x
  exact ((fderiv ℝ Y.h (Y.h.symm x)).le_opNorm _).trans
    (mul_le_mul (hy _) (hf _) (norm_nonneg _) ha)

omit [DecidableEq ι] in
lemma forward_total (t : ℝ) (N : ℕ) (X : Jet ι) :
    forward Y (total t N X) = total t N (fun a => forward Y (X a)) := by
  funext x
  simp only [total,forward,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]

lemma col_forward (F : Field ι) (i : ι) :
    col (forward Y F) i = Y.push (col F) i := by
  funext x
  let y := Y.h.symm x
  let u := F y
  let D := fderiv ℝ Y.h y
  have he : cproj i (D u) = ∑ j, cproj i (D (u j • Smooth.unit j)) := by
    rw [←map_sum,←map_sum,Evaluation.basis_repr]
  apply he.trans
  apply Finset.sum_congr rfl;intro j _
  rw [map_smul,map_smul,Complex.real_smul,Lift.component,Y.J_apply,Complex.real_smul,col_apply]
  exact mul_comm _ _

omit [DecidableEq ι] in
lemma omega_conjugate (h : Regular F) : omega (forward Y F) = conjugate Y (omega F) := by
  let U := forward Y F
  have hu : Regular U := forward_regular Y h
  obtain ⟨K,hK⟩ := hu.negative.lip
  funext x
  let y := Y.h.symm x
  let V := fun t => Y.h (wind F t y)
  have hv (t : ℝ) : HasDerivAt V ((-U) (V t)) t := by
    have e := (Y.smooth.differentiable (by simp) (wind F t y)).hasFDerivAt.comp_hasDerivAt
      t (h.velocity t y)
    rw [Pi.neg_apply,show U = forward Y F from rfl,forward]
    unfold V
    rw [Homeomorph.symm_apply_apply,←map_neg]
    exact e
  have hz : wind U 0 x = V 0 := by
    unfold V y
    rw [hu.initial,h.initial,Homeomorph.apply_symm_apply]
  have e := ODE_solution_unique_univ (v:=fun _ => -U) (s:=fun _ => Set.univ)
    (t₀:=0) (f:=fun t => wind U t x) (g:=V) (fun _ => hK.lipschitzOnWith)
    (fun t => ⟨hu.velocity t x,trivial⟩) (fun t => ⟨hv t,trivial⟩) hz
  exact congrFun e 1

omit [DecidableEq ι] in
lemma conjugate_near {j : Field ι} (ha : 0≤A) (hy : ∀ x, ‖fderiv ℝ Y.h x‖ ≤ A)
    (he : Near L g j) : Near (A*L) (conjugate Y g) (conjugate Y j) := by
  let K : ℝ≥0 := ⟨A,ha⟩
  have h : LipschitzWith K Y.h :=
    lipschitzWith_of_nnnorm_fderiv_le (Y.smooth.differentiable (by simp)) hy
  intro x
  exact (h.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (he _) ha)

omit [DecidableEq ι] in
lemma conjugate_chart (hg : Chart g) : Chart (conjugate Y g) := by
  refine ⟨Y.h.continuous.comp (hg.continuous.comp Y.h.symm.continuous),?_⟩
  intro v x
  rw [conjugate,conjugate,Y.inverse_deck,hg.deck v,Y.deck]

end HaefligerThurston.Prefix.Torus
