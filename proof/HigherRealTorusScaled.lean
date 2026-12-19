import HigherRealTorusPairScale

/-! Scalar inputs at the chosen scale, including control after the
fixed derivative loss and after smoothing. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Filter Scene Fourier Fourier.Tower AffinePlot.Sheets Prefix.Torus

variable {ι Ω : Type} [Fintype ι] [Scene Ω]
  {n m j d : ℕ} {a b : Ω → Fin j → Actual ι}

def scaled (d : ℕ) (t : Width.Param) (v : Fin j → Actual ι) : Batch ι j where
  v i := (t.val^d)⁻¹ • displacement (Mix.pick (v i))
  ok i := by
    refine ⟨(regular (Mix.pick (v i))).smooth.const_smul ((t.val^d)⁻¹),?_⟩
    exact fun w x => congrArg ((t.val^d)⁻¹ • ·) ((regular (Mix.pick (v i))).per w x)

lemma scaled_actual (d : ℕ) (t : Width.Param) (v : Fin j → Actual ι) (i : Fin j) :
    (scaled d t v).actual t d i = action (Mix.pick (v i)) := by
  funext x
  change x + t.val^d • ((t.val^d)⁻¹ • (action (Mix.pick (v i)) x - x)) = _
  rw [smul_inv_smul₀ (pow_pos t.property.1 d).ne',add_sub_cancel]

abbrev Covered (d : ℕ) (a : Ω → Fin j → Actual ι) :=
  ∀ i, Mark d (fun x => a x i)

lemma undo_time (x : Ω) (d : ℕ) (C : ℝ) :
    |((clock x).val^d)⁻¹| * (σ x^(2*(d+1))*C) = σ x^2 * C := by
  have hs := positive x
  change |((σ x^2)^d)⁻¹| * _ = _
  rw [abs_of_pos (by positivity),pow_mul,pow_succ (σ x ^ 2) d,mul_assoc ((σ x ^ 2)^d),inv_mul_cancel_left₀ (by positivity)]

lemma Covered.low (h : Covered d a) (r : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in stage, (scaled d (clock x) (a x)).Size r δ := by
  apply eventually_all.mpr
  intro i
  obtain ⟨C,_,e⟩ := (h i).ok.low r
  filter_upwards [e,tiny (Ω:=Ω) (by decide : 0 < 2) C hd] with x he ht
  let g := Mix.pick (a x i)
  have hs := size_smul (regular g).smooth
    ((Fourier.Tame.size g r).mono le_rfl he) ((clock x).val ^ d)⁻¹
  rw [undo_time] at hs
  exact hs.mono le_rfl ht

lemma Covered.high (h : Covered d a) :
    ∃ C K, (∀ r, 1 ≤ K r) ∧ ∀ᶠ x in stage, ∀ r, (env x).r₀ ≤ r →
      (scaled d (clock x) (a x)).Size r (charge C K x r) := by
  choose c k hn he using fun i => (h i).ok.high
  let C := Finset.univ.sup c
  let K (r : ℕ) := 1 + ∑ i, k i r
  have hk (i r) : 0 ≤ k i r := zero_le_one.trans (hn i r)
  have hK (r) : 1 ≤ K r := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hk i r)
  refine ⟨2*d+C,K,hK,?_⟩
  filter_upwards [eventually_all.mpr he] with x hx
  intro r hr i
  let g := Mix.pick (a x i)
  have hki (r) : k i r ≤ K r :=
    (Finset.single_le_sum (f:=fun j => k j r) (fun j _ => hk j r) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have h₁ : torusGauge g r ≤ charge C K x r :=
    (hx i r hr).trans (charge_mono (Finset.le_sup (f:=c) (Finset.mem_univ i)) (hk i) hki x _)
  have h₂ := size_smul (regular g).smooth ((Fourier.Tame.size g r).mono le_rfl h₁)
    ((clock x).val ^ d)⁻¹
  have hs := positive x
  apply h₂.mono le_rfl
  change |((σ x^2)^d)⁻¹| * _ ≤ _
  unfold charge Pass.high
  rw [pow_add,pow_mul,abs_of_pos (by positivity),mul_inv]
  exact le_of_eq (by ring)

lemma Covered.filtered_low (h : Covered d a) (n r : ℕ) :
    ∀ᶠ x in stage, ((scaled d (clock x) (a x)).filtered n (clock x)).Size r 1 := by
  have hn := smoothing_nn ι n r 0
  filter_upwards [h.low r (show 0 < (smoothingCost ι n r 0+1)⁻¹ by positivity)] with x hx
  apply (Batch.low _ n (clock x) hx).mono le_rfl
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact le_add_of_nonneg_right zero_le_one

lemma Covered.filtered_high (h : Covered d a) (n L : ℕ) :
    ∃ C K, (∀ r, 1 ≤ K r) ∧ ∀ᶠ x in stage, ∀ r, (env x).r₀ ≤ r →
      ((scaled d (clock x) (a x)).filtered n (clock x)).Size (r+L) (charge C K x r) := by
  obtain ⟨C,K,hK,e⟩ := h.high
  let W (r : ℕ) := max 1 (smoothingCost ι n r L * K r)
  refine ⟨2*L+C,W,fun r => le_max_left _ _,?_⟩
  filter_upwards [e] with x hx
  intro r hr
  apply (Batch.gain _ n (clock x) (hx r hr) L).mono le_rfl
  apply le_trans _ (charge_mono (C:=2*L+C) (K:=fun r => smoothingCost ι n r L*K r)
    le_rfl (fun i => mul_nonneg (smoothing_nn ..) (zero_le_one.trans (hK i)))
    (fun i => le_max_right _ _) x r)
  unfold charge Pass.high clock
  dsimp only
  rw [pow_add,pow_mul,mul_inv,inv_pow]
  exact le_of_eq (by ring)

lemma Covered.filtered_error (h : Covered d a) (n r : ℕ) :
    ∀ᶠ x in stage, ∀ i, Rapid.Size
      ((((scaled d (clock x) (a x)).filtered n (clock x)).v i) -
        (scaled d (clock x) (a x)).v i) r ((clock x).val^n) := by
  have hc := clip_nn ι (r+n)
  filter_upwards [h.low (r+n) (show 0 < (clipCost ι (r+n)+1)⁻¹ by positivity)] with x hx
  intro i
  apply (Batch.error _ n (clock x) hx i).mono le_rfl
  apply mul_le_of_le_one_right (pow_pos (clock x).property.1 n).le
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact le_add_of_nonneg_right zero_le_one

end HaefligerThurston.TorusCalc
