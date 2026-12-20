import FiniteCritical.LowTaylor
import FiniteCritical.FactorLocal

/-!
The compact Euler fields on the radii of the low-mode argument, using
the coordinate splitting in FactorRealEuler. The scalar cutoff equals
one on the support of the input.
-/
noncomputable section
namespace Critical.Low
open FiniteOrderTools.Rapid Metric Filter
open FiniteOrderTools.Factor
open scoped ContDiff Topology NNReal

variable {E F J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a b : ℝ}

def Holds (f : E → F) (r : ℝ) : Prop := ∀ x, r < ‖x‖ → f x = 0

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Holds.compact [ProperSpace E] {f : E → F} (h : Holds f a) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0:E) a)
    (fun x hx => h x (by simpa only [mem_closedBall_zero_iff,not_le] using hx))

lemma Holds.zero_d {f : E → F} (h : Holds f a) {x : E} (hx : a < ‖x‖) :
    fderiv ℝ f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact h _ hy
  rw [he.fderiv_eq,fderiv_fun_const]; rfl

lemma size_compact {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Size f r C := by
  have cap (j : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C :=
    (hc.iteratedFDeriv j).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv (m:=j) (by simp))
  choose c h using cap
  obtain ⟨B,hB⟩ := ((Set.finite_Iic r).image c).exists_le
  exact ⟨max 1 B,le_max_left _ _,fun x j hj =>
    (h j x).trans ((hB _ ⟨j,hj,rfl⟩).trans (le_max_right _ _))⟩

lemma size_family [Fintype J] {f : J → E → F}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hc : ∀ j, HasCompactSupport (f j)) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j, Size (f j) r C := by
  choose c _ h using fun j => size_compact (hf j) (hc j) r
  obtain ⟨B,hB⟩ := (Set.finite_range c).exists_le
  exact ⟨max 1 B,le_max_left _ _,fun j =>
    grow (h j) le_rfl ((hB _ ⟨j,rfl⟩).trans (le_max_right _ _))⟩

lemma size_scalar {f : E → F} (hf : ContDiff ℝ ∞ f) (h : Size f n a)
    (hb : 0 ≤ b) : Size (b • f) n (b*a) := by
  intro x j hj
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp)).contDiffAt,
    norm_smul,Real.norm_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (h x _ hj) hb

lemma plus_exists [CompleteSpace E] [Nontrivial E] {f : E → E}
    (hf : ContDiff ℝ ∞ f) (hs : Holds f b) (hn : 1 ≤ n)
    (h : Size f n a) (ha : a ≤ 1/2) :
    ∃ u : Diff E, move u = f ∧ Inside u.val b := by
  have hv (x : E) : ‖fderiv ℝ f x‖₊ ≤ (1/2:ℝ≥0) := by
    have h₁ := (h x 1 hn).trans ha
    rw [norm_iteratedFDeriv_one] at h₁
    exact NNReal.coe_le_coe.mp (by simpa using h₁)
  obtain ⟨D,hD,hf',hi⟩ := perturbation hf (by norm_num : (1/2:ℝ≥0)<1) hv
  have hp : Inside D.toEquiv b := by
    intro x hx
    change D x = x
    rw [hD,hs x hx,add_zero]
  refine ⟨⟨D.toEquiv,hf',hi,b,hp⟩,?_,hp⟩
  funext x
  change D x - x = _
  rw [hD,add_sub_cancel_left]

def lie (P V : E → E) (x : E) :=
  fderiv ℝ P x (V x) - fderiv ℝ V x (P x)

lemma lie_smooth {P V : E → E} (hp : ContDiff ℝ ∞ P) (hv : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (lie P V) :=
  ((hp.fderiv_right (m:=∞) (by simp)).clm_apply hv).sub
    ((hv.fderiv_right (m:=∞) (by simp)).clm_apply hp)

lemma size_sub {f g : E → F} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (sf : Size f n a) (sg : Size g n b) : Size (f-g) n (a+b) := by
  intro x j hj
  rw [iteratedFDeriv_sub (Calculus.lower hf hj) (Calculus.lower hg hj),Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add (sf x j hj) (sg x j hj))

lemma size_add {f g : E → F} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (sf : Size f n a) (sg : Size g n b) : Size (f+g) n (a+b) := by
  intro x j hj
  rw [iteratedFDeriv_add (Calculus.lower hf hj) (Calculus.lower hg hj),Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (sf x j hj) (sg x j hj))

lemma lie_size {P V : E → E} (hp : ContDiff ℝ ∞ P) (hv : ContDiff ℝ ∞ V)
    (sp : Size P (n+1) a) (sv : Size V (n+1) b) :
    Size (lie P V) n ((2:ℝ)^(n+1)*a*b) := by
  let L := ContinuousLinearMap.id ℝ (E →L[ℝ] E)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hd := hp.fderiv_right (m:=∞) (by simp)
  have he := hv.fderiv_right (m:=∞) (by simp)
  have h₁ := pair_size L hL hd hv (lower sp) (grow sv (Nat.le_succ _) le_rfl)
  have h₂ := pair_size L hL he hp (lower sv) (grow sp (Nat.le_succ _) le_rfl)
  exact grow (size_sub ((hd.clm_apply hv).of_le (by simp)) ((he.clm_apply hp).of_le (by simp))
    h₁ h₂) le_rfl (le_of_eq (by ring))

structure Fields (J E : Type) [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  P : J → E → E
  c : J → E → ℝ
  P_smooth : ∀ j, ContDiff ℝ ∞ (P j)
  P_support : ∀ j, Holds (P j) 1
  c_smooth : ∀ j, ContDiff ℝ ∞ (c j)
  c_compact : ∀ j, HasCompactSupport (c j)
  affine : ∀ j x y, ‖x‖ ≤ 9/32 → ‖y‖ ≤ 9/32 →
    P j y - P j x = fderiv ℝ (P j) x (y-x)
  split : ∀ p : E → E, ContDiff ℝ ∞ p → Holds p (9/32) →
    ∀ x, ∑ j, lie (P j) (c j • p) x = p x


section Euler
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Space (I : Type) := EuclideanSpace ℝ I

def cutoff (I : Type) [Fintype I] : ContDiffBump (0:Space I) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

def axis (i : I) : Space I := EuclideanSpace.single i 1

def affineField : Option I → Space I → Space I
  | none => id
  | some i => fun _ => -axis i

def weight : Option I → Space I → ℝ
  | none => fun _ => 1
  | some i => fun x => x i

def factor (I : Type) [Fintype I] := ((Fintype.card I:ℝ)+1)⁻¹

def fixed (j : Option I) : Space I → Space I :=
  (cutoff I : Space I → ℝ) • affineField j

def coeff (j : Option I) (x : Space I) := cutoff I x * (weight j x * factor I)

lemma field_smooth (j : Option I) : ContDiff ℝ ∞ (affineField j) := by
  cases j with
  | none => exact contDiff_id
  | some _ => exact contDiff_const

omit [DecidableEq I] in
lemma weight_smooth (j : Option I) : ContDiff ℝ ∞ (weight j) := by
  cases j with
  | none => exact contDiff_const
  | some i => exact (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff

omit [DecidableEq I] in
lemma coeff_smooth (j : Option I) : ContDiff ℝ ∞ (coeff j) :=
  (cutoff I).contDiff.mul ((weight_smooth _).mul contDiff_const)

omit [DecidableEq I] in
lemma coeff_compact (j : Option I) : HasCompactSupport (coeff j) :=
  HasCompactSupport.mul_right (f':=fun x => weight j x * factor I)
    (cutoff I).hasCompactSupport

omit [DecidableEq I] in
lemma coeff_eq (j : Option I) {p : Space I → Space I} (h : Holds p (9/32)) :
    coeff j • p = weight j • (factor I • p) := by
  funext x
  change (cutoff I x * (weight j x * factor I)) • p x = weight j x • (factor I • p x)
  by_cases hx : ‖x‖ ≤ 1/2
  · have e : cutoff I x = 1 := (cutoff I).one_of_mem_closedBall
      (by rw [mem_closedBall_zero_iff];exact hx)
    rw [e,one_mul,mul_smul]
  · rw [h x (by linarith),smul_zero,smul_zero,smul_zero]

lemma fixed_small (j : Option I) {x : Space I} (h : ‖x‖ ≤ 1/2) :
    fixed j x = affineField j x := by
  have e : cutoff I x = 1 := (cutoff I).one_of_mem_closedBall
    (by rw [mem_closedBall_zero_iff];exact h)
  change cutoff I x • affineField j x = _
  rw [e,one_smul]

lemma fixed_support (j : Option I) : Holds (fixed j) 1 := by
  intro x hx
  have e : cutoff I x = 0 := (cutoff I).zero_of_le_dist
    (by rw [dist_zero_right];exact hx.le)
  change cutoff I x • affineField j x = _
  rw [e,zero_smul]

lemma fixed_d (j : Option I) {x : Space I} (h : ‖x‖ ≤ 9/32) :
    fderiv ℝ (fixed j) x = fderiv ℝ (affineField j) x := by
  have hv : ‖x‖ < 1/2 := by linarith
  have he : fixed j =ᶠ[𝓝 x] affineField j := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hv)] with y hy
    exact fixed_small j hy.le
  exact he.fderiv_eq

lemma fixed_affine (j : Option I) (x y : Space I) (hx : ‖x‖ ≤ 9/32) (hy : ‖y‖ ≤ 9/32) :
    fixed j y - fixed j x = fderiv ℝ (fixed j) x (y-x) := by
  rw [fixed_d j hx,fixed_small j (show ‖x‖ ≤ 1/2 by linarith),
    fixed_small j (show ‖y‖ ≤ 1/2 by linarith)]
  cases j with
  | none => rw [affineField,fderiv_id]; rfl
  | some _ => rw [affineField,fderiv_fun_const,sub_self]; rfl

lemma fixed_lie (j : Option I) {v : Space I → Space I}
    (hv : Holds v (9/32)) (x : Space I) :
    lie (fixed j) v x = lie (affineField j) v x := by
  unfold lie
  by_cases hx : ‖x‖ ≤ 9/32
  · rw [fixed_d j hx,fixed_small j (show ‖x‖ ≤ 1/2 by linarith)]
  · rw [hv x (lt_of_not_ge hx),hv.zero_d (lt_of_not_ge hx),map_zero,map_zero]
    rfl

lemma translation_lie (i : I) {v : Space I → Space I} (hv : ContDiff ℝ ∞ v)
    (x : Space I) :
    lie (affineField (some i)) (weight (some i) • v) x =
      v x + x i • fderiv ℝ v x (axis i) := by
  let L := EuclideanSpace.proj (𝕜:=ℝ) i
  have ha : L (axis i) = 1 := by
    change axis i i = 1
    simp [axis]
  change fderiv ℝ (fun _ : Space I => -axis i) x ((⇑L • v) x) -
    fderiv ℝ (⇑L • v) x (-axis i) = _
  rw [fderiv_fun_const,Pi.zero_apply,zero_apply,
    map_neg,zero_sub,neg_neg,
    fderiv_smul L.hasFDerivAt.differentiableAt (hv.differentiable (by simp) x),
    add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,L.hasFDerivAt.fderiv,ha,one_smul,
    add_comm]
  rfl

lemma radial_lie (v : Space I → Space I) (x : Space I) :
    lie (affineField (none : Option I)) (weight (none : Option I) • v) x =
      v x - fderiv ℝ v x x := by
  have he : weight (none : Option I) • v = v := by
    funext y
    exact one_smul ℝ (v y)
  rw [he,lie,affineField,fderiv_id]
  rfl

/-- The precise n+1 vector-field pairs with the cutoff equal to one on B(0,1/2). -/
def euler (I : Type) [Fintype I] [DecidableEq I] : Fields (Option I) (Space I) where
  P := fixed
  c := coeff
  P_smooth j := (cutoff I).contDiff.smul (field_smooth j)
  P_support := fixed_support
  c_smooth := coeff_smooth
  c_compact := coeff_compact
  affine := fixed_affine
  split p hp hs x := by
    let v := factor I • p
    have hs' (j : Option I) : Holds (coeff j • p) (9/32) := by
      intro y hy
      change coeff j y • p y = 0
      rw [hs y hy,smul_zero]
    simp_rw [fixed_lie _ (hs' _) x, coeff_eq _ hs]
    have hv : ContDiff ℝ ∞ v := hp.const_smul (factor I)
    change ∑ j : Option I, lie (affineField j) (weight j • v) x = p x
    rw [Fintype.sum_option,radial_lie]
    simp_rw [translation_lie _ hv]
    have haxis : ∑ i, x i • axis i = x := by
      simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,axis] using
        (EuclideanSpace.basisFun I ℝ).sum_repr x
    have he : ∑ i, x i • fderiv ℝ v x (axis i) = fderiv ℝ v x x := by
      simp_rw [← map_smul]
      rw [← map_sum,haxis]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,he]
    calc
      _ = ((Fintype.card I:ℝ)+1) • v x := by
        rw [add_smul,one_smul,Nat.cast_smul_eq_nsmul ℝ]
        change v x - fderiv ℝ v x x + (Fintype.card I • v x + fderiv ℝ v x x) = _
        abel
      _ = p x := smul_inv_smul₀ (by positivity : (Fintype.card I:ℝ)+1 ≠ 0) _

end Euler

namespace Fields
variable [Fintype J] (S : Fields J E)

def V (j : J) (p : E → E) := S.c j • p
def leading (j : J) (p : E → E) := lie (S.P j) (S.V j p)

lemma V_smooth {p : E → E} (hp : ContDiff ℝ ∞ p) (j : J) : ContDiff ℝ ∞ (S.V j p) :=
  (S.c_smooth _).smul hp

lemma V_support {p : E → E} (hs : Holds p b) (j : J) : Holds (S.V j p) b := by
  intro x hx
  change S.c j x • p x = 0
  rw [hs x hx,smul_zero]

lemma leading_smooth {p : E → E} (hp : ContDiff ℝ ∞ p) (j : J) :
    ContDiff ℝ ∞ (S.leading j p) :=
  lie_smooth (S.P_smooth _) (S.V_smooth hp _)

structure Control (n : ℕ) (A K : ℝ) : Prop where
  ge : 1 ≤ K
  left : ∀ j, Size (S.P j) (n+2) K
  right : ∀ {p : E → E} {ε : ℝ}, ContDiff ℝ ∞ p → 0 ≤ ε → Size p (n+2) (A*ε) →
    ∀ j, Size (S.V j p) (n+2) (K*ε)
  main : ∀ {p : E → E} {ε : ℝ}, ContDiff ℝ ∞ p → 0 ≤ ε → Size p (n+2) (A*ε) →
    ∀ j, Size (S.leading j p) (n+1) (K*ε)

/-- The cost constant is uniform over the finite list and over the inputs. -/
theorem control [ProperSpace E] (r : ℕ) (hA : 0 ≤ a) :
    ∃ K : ℝ, S.Control r a K := by
  obtain ⟨P,hP,sP⟩ := size_family S.P_smooth (fun j => (S.P_support j).compact) (r+2)
  obtain ⟨C,hC,sC⟩ := size_family S.c_smooth S.c_compact (r+2)
  let D := (2:ℝ)^(r+2)*C*a
  let R := (2:ℝ)^(r+2)*P*D
  have hP' : 0 ≤ P := zero_le_one.trans hP
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hD : 0 ≤ D := by unfold D; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have v {p : E → E} {ε : ℝ} (hp : ContDiff ℝ ∞ p)
      (s : Size p (r+2) (a*ε)) (j : J) : Size (S.V j p) (r+2) (D*ε) := by
    have t := pair_size (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.opNorm_lsmul_le)
      (S.c_smooth j) hp (sC j) s
    exact grow t le_rfl (le_of_eq (by unfold D;ring))
  refine ⟨P+D+R, ⟨by linarith, fun j => grow (sP j) le_rfl (by linarith), ?_, ?_⟩⟩
  · intro p ε hp hε s j
    exact grow (v hp s j) le_rfl (mul_le_mul_of_nonneg_right (by linarith) hε)
  · intro p ε hp hε s j
    have t := lie_size (S.P_smooth j) (S.V_smooth hp j) (sP j) (v hp s j)
    refine grow t le_rfl ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (show R ≤ P+D+R by linarith) hε
end Fields
end Critical.Low

