import FourierVerticalRecon
/-!
# Every permitted strip is sent to the extended strip with one uniform witness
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

namespace Actor
variable (u : Actor a X Y r) {T : ℝ}

lemma uniform_motion :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ i in cofinite, ∀ t z, ‖u.g i t z-u.L i z‖≤C := by
  obtain ⟨b,p⟩ := u.regular.direct.2 0
  refine ⟨1+max b 0,by positivity,?_⟩
  have h : Vanishes a (relative u.g) := u.regular.rapid
  filter_upwards [h.small zero_lt_one] with i v
  intro t z
  have a := v t (u.g i (AffinePlot.last r) z)
  change ‖u.g i t ((u.g i (AffinePlot.last r)).symm (u.g i (AffinePlot.last r) z))- _‖≤1 at a
  rw [Equiv.symm_apply_apply] at a
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add a ((p i z).value.trans (le_max_left ..)))

lemma projected :
    ∃ W : Witness a, ∃ C : ℝ, 1≤C ∧ ∀ i t z (d : X.allowed),
      |⟪(d.val.axis i).vector,u.forward i t z⟫| ≤
        C*|⟪(d.val.axis i).vector,z⟫|+C*exp (-W.val i) := by
  obtain ⟨W,D,f⟩ := u.narrow
  obtain ⟨M,b,h⟩ := u.both_bound
  refine ⟨W,max M D,b.trans (le_max_left ..),fun i t z v => ?_⟩
  let x := Graph.Sheet.change X.anchor Y.anchor z
  let w := (v.val.axis i).vector
  have e : ‖w‖=1 := (v.val.axis i).unit
  obtain ⟨l,a,k⟩ := u.scalar i
  have c := k w (v.property i)
  have s : l≤M := by
    have t := ((u.L i).toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (h i).1 (norm_nonneg _))
    change ‖u.L i w‖≤M*‖w‖ at t
    rwa [c.1,norm_smul,e,mul_one,mul_one,Real.norm_eq_abs,abs_of_pos a] at t
  have y : ⟪w,x⟫=⟪w,z⟫ := by
    unfold x
    rw [change_eq,inner_add_right,u.link.orthogonal z (v.property i),add_zero]
  have p := f i t x w (v.property i)
  rw [inner_sub_right,c.2,y,e,mul_one] at p
  have t₀ := abs_add_le (l*⟪w,z⟫) (⟪w,u.g i t x⟫-l*⟪w,z⟫)
  rw [add_sub_cancel,abs_mul,abs_of_pos a] at t₀
  exact t₀.trans (add_le_add (mul_le_mul_of_nonneg_right (s.trans (le_max_left ..)) (abs_nonneg _))
    (p.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le)))

theorem image (W : Witness a) (b : 0≤T) (d : 0<δ) :
    ∃ (w : Witness a) (B : ℝ), 0≤B ∧ ∀ᶠ i in cofinite,
      ∀ (v : X.allowed) (s : Finset X.allowed) z t, Zone X v s W T δ i z →
        Zone Y (u.link.extend v) (s.image u.link.extend) w B δ i (u.forward i t z) := by
  obtain ⟨M,hM,h⟩ := u.uniform_motion
  obtain ⟨L,hL,e⟩ := u.both_bound
  obtain ⟨v,D,hD,q⟩ := u.projected
  have l := zero_le_one.trans hL
  have c := zero_le_one.trans hD
  let B := M+L*(T+Fintype.card ι)
  have k : 0≤B := by unfold B;positivity
  refine ⟨W.meet v,B+(D*T+D),by positivity,?_⟩
  filter_upwards [h] with i p
  rintro a s z t ⟨g,r,y,y₀,w⟩
  refine ⟨?_,u.forward_deep i r d.le t,u.link.extend y,?_,?_⟩
  · let x := Graph.Sheet.change X.anchor Y.anchor z
    have hx : ‖x‖≤T+Fintype.card ι := by
      unfold x
      rw [change_eq]
      exact (norm_add_le _ _).trans (add_le_add g (delta_bound ..))
    apply le_trans _ (le_add_of_nonneg_right (by positivity : 0≤D*T+D))
    exact (norm_le_norm_sub_add (u.g i t x) (u.L i x)).trans
      (add_le_add (p t x) (((u.L i).toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul (e i).1 hx (norm_nonneg _) l)))
  · exact y₀.imp (congrArg _) (fun t => Finset.mem_image_of_mem _ t)
  have u₀ := exp_le_exp.mpr (neg_le_neg (W.left v i))
  have u₁ := exp_le_exp.mpr (neg_le_neg (W.right v i))
  apply (q i t z y).trans
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_right u₀ b)) c)
    (mul_le_mul_of_nonneg_left u₁ c))
  rw [show D*(exp (-(W.meet v).val i)*T)+D*exp (-(W.meet v).val i) =
      exp (-(W.meet v).val i)*(D*T+D) by ring]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left k) (exp_pos _).le

end Actor

end HaefligerThurston.Fourier.Vertical
