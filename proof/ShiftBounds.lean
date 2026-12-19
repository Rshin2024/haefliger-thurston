import Shift
import RapidModerate
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Derivatives of the rational shifts and polynomial chart bounds

The exact one-variable formula includes the zero-shift case. We then
bound Fréchet derivatives with the sup norm on the plane. All bounds
concern actual compactly supported group elements and their inverses.
-/

noncomputable section
namespace HaefligerThurston.Shifts
open Filter Topology Set Metric
open HaefligerThurston.Rapid HaefligerThurston.Slots
open scoped ContDiff

lemma rat_smooth {d x : ℝ} (h : 0 < 1 + d*x) : ContDiffAt ℝ ∞ (rat d) x :=
  contDiffAt_id.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) h.ne'

lemma rat_first {d x : ℝ} (h : 0 < 1 + d*x) :
    HasDerivAt (rat d) (((1 + d*x)⁻¹)^2) x := by
  have hd : HasDerivAt (fun y : ℝ => 1 + d*y) d x := by
    simpa using ((hasDerivAt_id x).const_mul d).const_add 1
  convert! (hasDerivAt_id x).div hd h.ne' using 1
  simp only [id_eq,inv_pow]
  rw [show 1*(1+d*x)-x*d = 1 by ring,one_div]

lemma rat_higher (k : ℕ) {d x : ℝ} (h : 0 < 1 + d*x) :
    iteratedDeriv (k+1) (rat d) x =
      ((k+1).factorial:ℝ) * (-d)^k * ((1 + d*x)⁻¹)^(k+2) := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_one,(rat_first h).deriv]
  | succ k ih =>
    have hd : HasDerivAt (fun y : ℝ => 1 + d*y) d x := by
      simpa using ((hasDerivAt_id x).const_mul d).const_add 1
    have he : iteratedDeriv (k+1) (rat d) =ᶠ[𝓝 x]
        fun y => ((k+1).factorial:ℝ) * (-d)^k * ((1 + d*y)⁻¹)^(k+2) := by
      filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact ih hy
    have hs := ((hd.inv h.ne').pow (k+2)).const_mul (((k+1).factorial:ℝ) * (-d)^k)
    rw [iteratedDeriv_succ,he.deriv_eq]
    change deriv (fun y => ((k+1).factorial:ℝ) * (-d)^k *
      (((fun y => 1+d*y)⁻¹) ^ (k+2)) y) x = _
    rw [hs.deriv,Nat.factorial_succ (k+1)]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Pi.inv_apply,
      div_eq_mul_inv, ← inv_pow, show k + 2 - 1 = k + 1 by omega]
    ring

lemma rat_order (k : ℕ) {d x : ℝ} (h : 0 < 1 + d*x) :
    ‖iteratedFDeriv ℝ (k+1) (rat d) x‖ =
      ((k+1).factorial:ℝ) * |d|^k * ((1 + d*x)⁻¹)^(k+2) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,rat_higher k h,
    Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (inv_pos.mpr h)]

lemma rat_bound (k : ℕ) {d x M : ℝ} (h : 0 < 1 + d*x)
    (hz : |rat d x| ≤ 1) (hd : |d| ≤ M) (hb : (1 + d*x)⁻¹ ≤ M) :
    ‖iteratedFDeriv ℝ k (rat d) x‖ ≤ k.factorial * M^(2*k) := by
  have hm := (abs_nonneg _).trans hd
  cases k with
  | zero => simpa [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hz
  | succ k =>
    rw [rat_order k h,show 2*(k+1) = k+(k+2) by omega,pow_add M k (k+2),← mul_assoc]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd k) (Nat.cast_nonneg _))
      (pow_le_pow_left₀ (inv_pos.mpr h).le hb _) (by positivity) (by positivity)

def mass (i : Index) : ℝ := 1 + (i.1:ℝ) + i.2
lemma mass_one (i : Index) : 1 ≤ mass i := by
  unfold mass; linarith [Nat.cast_nonneg (α := ℝ) i.1,Nat.cast_nonneg (α := ℝ) i.2]
lemma mass_pos (i : Index) : 0 < mass i := zero_lt_one.trans_le (mass_one i)
lemma scale_le (r : ℕ) : (r:ℝ)*ε ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg _) ε_le_one
lemma left_mass (i : Index) : 1 + (i.1:ℝ)*ε ≤ mass i := by
  unfold mass; linarith [scale_le i.1,Nat.cast_nonneg (α := ℝ) i.2]
lemma right_mass (i : Index) : 1 + (i.2:ℝ)*ε ≤ mass i := by
  unfold mass; linarith [scale_le i.2,Nat.cast_nonneg (α := ℝ) i.1]

lemma advance_bound (k r : ℕ) {x M : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (h : 1 + (r:ℝ)*ε ≤ M) :
    ‖iteratedFDeriv ℝ k (advance r) x‖ ≤ k.factorial * M^(2*k) := by
  apply rat_bound k (denom_pos r hx.1)
  · change |advance r x| ≤ 1
    rw [abs_of_pos (advance_interval r hx).1]
    exact (advance_interval r hx).2.le
  · rw [abs_of_nonneg (scale_nonneg r)]
    linarith
  · exact (inv_le_one_of_one_le₀ (denom_one r hx.1)).trans (by linarith [scale_nonneg r])

lemma retreat_bound (k r : ℕ) {x M : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (h : 1 + (r:ℝ)*ε ≤ M) :
    ‖iteratedFDeriv ℝ k (retreat r) (advance r x)‖ ≤ k.factorial * M^(2*k) := by
  have hd : 0 < 1 + -((r:ℝ)*ε)*advance r x := by
    rw [retreat_denom r hx.1]
    exact inv_pos.mpr (denom_pos r hx.1)
  apply rat_bound k hd
  · change |retreat r (advance r x)| ≤ 1
    rw [retreat_advance r hx.1,abs_of_pos hx.1]
    exact hx.2.le
  · rw [abs_neg,abs_of_nonneg (scale_nonneg r)]
    linarith
  · rw [retreat_denom r hx.1,inv_inv]
    exact (add_le_add_right (mul_le_of_le_one_right (scale_nonneg r) hx.2.le) _).trans h


/-! ## The two-variable maps -/

lemma rat_projected {d : ℝ} {p : Plane} (L : Plane →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (h : 0 < 1 + d*(L p)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (rat d ∘ L) p‖ ≤ ‖iteratedFDeriv ℝ k (rat d) (L p)‖ := by
  let s := {x : ℝ | 0 < 1 + d*x}
  have hs : IsOpen s := isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  have hs' : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have hp : L p ∈ s := h
  have hp' : p ∈ L ⁻¹' s := hp
  have hf : ContDiffOn ℝ ∞ (rat d) s := fun _ hx => (rat_smooth hx).contDiffWithinAt
  have he := L.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hs'.uniqueDiffOn hp
    (i := k) (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ hs' hp',iteratedFDerivWithin_of_isOpen _ hs hp] at he
  rw [he]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa using (show ‖L‖ ^ k ≤ 1 from pow_le_one₀ (norm_nonneg L) hL)

lemma rat_pair {d e B : ℝ} {p : Plane} (hd : 0 < 1 + d*p.1) (he : 0 < 1 + e*p.2)
    (k : ℕ) (h₁ : ‖iteratedFDeriv ℝ k (rat d) p.1‖ ≤ B)
    (h₂ : ‖iteratedFDeriv ℝ k (rat e) p.2‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun q : Plane => (rat d q.1,rat e q.2)) p‖ ≤ B := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let K := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
  have hK : ‖K‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  have hf : ContDiffAt ℝ ∞ (rat d ∘ L) p := (rat_smooth hd).comp p L.contDiff.contDiffAt
  have hg : ContDiffAt ℝ ∞ (rat e ∘ K) p := (rat_smooth he).comp p K.contDiff.contDiffAt
  change ‖iteratedFDeriv ℝ k (fun q => ((rat d ∘ L) q,(rat e ∘ K) q)) p‖ ≤ B
  rw [iteratedFDeriv_prodMk hf hg (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg _).trans h₁)
  intro v
  rw [Prod.norm_def]
  exact max_le
    (((iteratedFDeriv ℝ k (rat d ∘ L) p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((rat_projected L hL hd k).trans h₁) (by positivity)))
    (((iteratedFDeriv ℝ k (rat e ∘ K) p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((rat_projected K hK he k).trans h₂) (by positivity)))

theorem shift_bound (i : Index) (k : ℕ) {p : Plane} (hp : p ∈ active) :
    ‖iteratedFDeriv ℝ k (act (shift i)) p‖ ≤ k.factorial * mass i ^ (2*k) := by
  rw [((shift_local i hp).iteratedFDeriv ℝ k).eq_of_nhds]
  exact rat_pair (denom_pos i.1 hp.1.1) (denom_pos i.2 hp.2.1) k
    (advance_bound k i.1 hp.1 (left_mass i)) (advance_bound k i.2 hp.2 (right_mass i))

theorem shift_inv_bound (i : Index) (k : ℕ) {p : Plane} (hp : p ∈ active) :
    ‖iteratedFDeriv ℝ k (act (shift i)⁻¹) (act (shift i) p)‖ ≤ k.factorial * mass i ^ (2*k) := by
  change ‖iteratedFDeriv ℝ k (act (shift i)⁻¹) (shift i • p)‖ ≤ _
  rw [((shift_inv_local i hp).iteratedFDeriv ℝ k).eq_of_nhds,shift_smul i hp]
  have hd (r : ℕ) {x : ℝ} (hx : 0 < x) : 0 < 1 + -((r:ℝ)*ε)*advance r x := by
    rw [retreat_denom r hx]
    exact inv_pos.mpr (denom_pos r hx)
  exact rat_pair (p := forward i p) (hd i.1 hp.1.1) (hd i.2 hp.2.1) k
    (retreat_bound k i.1 hp.1 (left_mass i)) (retreat_bound k i.2 hp.2 (right_mass i))


/-! ## Charts composed with an arbitrary fixed compression -/

private lemma on_compact (D : Set Plane) (hD : IsCompact D) (g : Diff Plane) (n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p ∈ D, At (act g) n p K := by
  have bound (k : ℕ) : ∃ C : ℝ, ∀ p ∈ D, ‖iteratedFDeriv ℝ k (act g) p‖ ≤ C :=
    hD.exists_bound_of_continuousOn ((smooth g).continuous_iteratedFDeriv (by simp)).continuousOn
  choose C hC using bound
  obtain ⟨A,hA⟩ := Finite.exists_le (fun k : Fin (n+1) => C k)
  refine ⟨max A 1,le_max_right _ _,?_⟩
  intro p hp k hk
  exact (hC k p hp).trans ((hA ⟨k,Nat.lt_succ_of_le hk⟩).trans (le_max_left _ _))

private lemma combined (G F : Diff Plane) {p : Plane} {n : ℕ} {C D : ℝ}
    (hG : At (act G) n (act F p) C) (hD : 1 ≤ D)
    (hF : ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k (act F) p‖ ≤ D^k) :
    At (act (G*F)) n p (n.factorial * C * D^n) := by
  rw [acts]
  intro k hk
  apply (norm_iteratedFDeriv_comp_le (n:=k) (smooth G) (smooth F)
    (by simp) p (hG.mono hk le_rfl) (fun j hj hjk => hF j hj (hjk.trans hk))).trans
  have hc := hG.nonneg
  have hd : 0 ≤ D := zero_le_one.trans hD
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) hc)
    (pow_le_pow_right₀ hD hk) (by positivity) (by positivity)

lemma shift_at (i : Index) (n : ℕ) {p : Plane} (hp : p ∈ active) :
    At (act (shift i)) n p (n.factorial * mass i ^ (2*n)) := by
  intro k hk
  have hm := mass_pos i
  exact (shift_bound i k hp).trans (mul_le_mul
    (Nat.cast_le.mpr (Nat.factorial_le hk))
    (pow_le_pow_right₀ (mass_one i) (Nat.mul_le_mul_left 2 hk)) (by positivity) (by positivity))

lemma shift_inv_at (i : Index) (n : ℕ) {p : Plane} (hp : p ∈ active) :
    At (act (shift i)⁻¹) n (act (shift i) p) (n.factorial * mass i ^ (2*n)) := by
  intro k hk
  have hm := mass_pos i
  exact (shift_inv_bound i k hp).trans (mul_le_mul
    (Nat.cast_le.mpr (Nat.factorial_le hk))
    (pow_le_pow_right₀ (mass_one i) (Nat.mul_le_mul_left 2 hk)) (by positivity) (by positivity))

lemma active_closedBall : active ⊆ closedBall (0:Plane) 1 := by
  intro p hp
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_of_nonneg hp.1.1.le,
    Real.norm_of_nonneg hp.2.1.le]
  exact max_le hp.1.2.le hp.2.2.le


lemma chart_at {D : Set Plane} {J : Diff Plane}
    (h : MapsTo (act J) D active) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Index) (p : Plane), p ∈ D →
      At (act ((layout D J).H i)) n p (C * mass i ^ (2*n)) ∧
      At (act ((layout D J).H i)⁻¹) n
        (act ((layout D J).H i) p) (C * mass i ^ (2*n)) := by
  have hB := isCompact_closedBall (0:Plane) 1
  obtain ⟨K,hK,hK'⟩ := on_compact _ (hB.image (smooth J⁻¹).continuous) J n
  obtain ⟨L,hL,hL'⟩ := on_compact _ hB J⁻¹ n
  let P := (n.factorial:ℝ) * n.factorial * K^n
  let Q := (n.factorial:ℝ) * L * (n.factorial:ℝ)^n
  have hk : 0 ≤ K := zero_le_one.trans hK
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨max P Q,hP.trans (le_max_left _ _),?_⟩
  intro i p hp
  rw [chart_eq]
  have hm := mass_pos i
  have hf : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hp' := active_closedBall (h hp)
  constructor
  · have hJ : At (act J) n p K := hK' p ⟨act J p,hp',inv_smul_smul J p⟩
    have est (k : ℕ) (h₁ : 1 ≤ k) (hkn : k ≤ n) : ‖iteratedFDeriv ℝ k (act J) p‖ ≤ K^k :=
      (hJ k hkn).trans (le_self_pow₀ hK (by omega : k ≠ 0))
    have hb := combined (shift i) J (p:=p) (shift_at i n (h hp)) hK est
    apply hb.mono le_rfl
    calc
      _ = P * mass i ^ (2*n) := by unfold P; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [mul_inv_rev,acts (shift i) J,Function.comp_apply]
    have hb : At (act J⁻¹) n (act (shift i)⁻¹ (act (shift i) (act J p))) L := by
      rw [show act (shift i)⁻¹ (act (shift i) (act J p)) = act J p from inv_smul_smul _ _]
      exact hL' _ hp'
    have hd : 1 ≤ (n.factorial:ℝ)*(mass i)^2 :=
      one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ (mass_one i))
    have est (k : ℕ) (h₁ : 1 ≤ k) (hkn : k ≤ n) :
        ‖iteratedFDeriv ℝ k (act (shift i)⁻¹) (act (shift i) (act J p))‖ ≤
        ((n.factorial:ℝ) * (mass i)^2)^k := by
      rw [mul_pow,← pow_mul]
      exact (shift_inv_bound i k (h hp)).trans (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Nat.factorial_le hkn)).trans
          (le_self_pow₀ hf (by omega : k ≠ 0))) (by positivity))
    have hz := combined J⁻¹ (shift i)⁻¹ (p:=act (shift i) (act J p)) hb hd est
    apply hz.mono le_rfl
    calc
      _ = Q * mass i ^ (2*n) := by unfold Q; rw [mul_pow,← pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Uniform polynomial jet bounds in exactly the form needed for conjugation. -/
theorem chart_bounds {D : Set Plane} {J : Diff Plane}
    (h : MapsTo (act J) D active) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Index) (p : Plane), p ∈ D →
      At (fderiv ℝ (act ((layout D J).H i))) n p (C * mass i ^ (2*(n+1))) ∧
      At (fderiv ℝ (act ((layout D J).H i)⁻¹)) n
        (act ((layout D J).H i) p) (C * mass i ^ (2*(n+1))) := by
  obtain ⟨C,hC,hb⟩ := chart_at h (n+1)
  exact ⟨C,hC,fun i p hp => ⟨(hb i p hp).1.next,(hb i p hp).2.next⟩⟩

lemma mass_moderate :
    Moderate (fun i : Index => Real.log (↑(i.1+i.2) + (1:ℝ))) mass := by
  refine ⟨fun i => (mass_pos i).le,1,1,zero_le_one,zero_le_one,fun i => ?_⟩
  rw [one_mul,one_mul,Real.exp_log (by positivity),Nat.cast_add,mass]
  exact le_of_eq (by ring)

/-- The logarithmic slot weight controls both chart directions. -/
theorem controlled {D : Set Plane} {J : Diff Plane} (h : MapsTo (act J) D active) :
    Controlled (fun i : Index => Real.log (↑(i.1+i.2) + (1:ℝ))) D (layout D J).H := by
  intro n
  obtain ⟨C,hC,hb⟩ := chart_bounds h n
  have ha := (Moderate.const _ hC).mul (mass_moderate.pow (2*(n+1)))
  exact ⟨_,_,ha,ha,fun i p hp => (hb i p hp).1,fun i p hp => (hb i p hp).2⟩

end HaefligerThurston.Shifts
