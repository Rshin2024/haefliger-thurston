import HigherRealTorusScaled

/-! Reading a template letter at time σ². The raw and smoothed lifts
are compared before projection to the actual torus group. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Filter Scene Fourier Fourier.Tower AffinePlot.Sheets Prefix.Phase

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Scene Ω]
  {n m j d : ℕ} {a b : Ω → Fin j → Actual ι}
  {P : TorusJets.Precision} {B : P.Level}

def emit (n : ℕ) (t : Width.Param) (v : Fin j → Actual ι) (z : B.G (standard ι) j) :=
  ((scaled P.d t v).filtered n t).run t z

def raw (a : Ω → Fin j → Actual ι) (z : B.G (standard ι) j) (x : Ω) :=
  (scaled P.d (clock x) (a x)).run (clock x) z

def cooked (n : ℕ) (a : Ω → Fin j → Actual ι) (z : B.G (standard ι) j) (x : Ω) :=
  emit n (clock x) (a x) z

def shown (n : ℕ) (a : Ω → Fin j → Actual ι) (z : B.G (standard ι) j) (x : Ω) :=
  (torus ι).ρ (cooked n a z x)

lemma charge_ge {K : ℕ → ℝ} (hK : ∀ r, 1 ≤ K r) (x : Ω) (C r : ℕ) :
    1 ≤ charge C K x r :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hK _)
    ((one_le_inv₀ (pow_pos (positive x) C)).mpr (pow_le_one₀ (positive x).le (unit x))))
    ((env x).Mn _)

theorem Covered.managed (h : Covered P.d a) (n : ℕ) (z : B.G (standard ι) j) :
    Managed 0 (cooked n a z) := by
  obtain ⟨L,δ,hd,hL⟩ := Batch.high z
  constructor
  · intro r
    obtain ⟨C,hC,e⟩ := hL r
    refine ⟨C,hC,?_⟩
    filter_upwards [h.filtered_low n L,h.filtered_low n (r+L),small_clock (Ω:=Ω) hd]
      with x u v hx
    have t := e (clock x) hx _ u _ le_rfl v
    rw [mul_one] at t
    exact t
  · obtain ⟨C,K,hK,hw⟩ := h.filtered_high n L
    choose A hA e using hL
    apply Expense.priced (C:=C) (D:=0) hK A hA
    filter_upwards [hw,h.filtered_low n L,small_clock (Ω:=Ω) hd] with x u v hx
    intro r hr
    apply (e r (clock x) hx _ v _ (charge_ge hK x C r) (u r hr)).trans
    rw [pow_zero,inv_one,mul_one]
    exact mul_le_of_le_one_left (mul_nonneg (hA _) (charge_nn _ hK _ _)) (clock x).property.2

lemma Covered.mark (h : Covered P.d a) (n : ℕ) (z : B.G (standard ι) j) :
    Mark 0 (shown n a z) :=
  Mark.ofLift (h.managed n z) (Eventually.of_forall fun _ => rfl)

lemma Covered.pick (h : Covered P.d a) (n : ℕ) (z : B.G (standard ι) j) :
    ∀ᶠ x in stage, Mix.pick (shown n a z x) = cooked n a z x :=
  (h.managed n z).selected (Eventually.of_forall fun _ => rfl)

def Fine (d n : ℕ) (a b : Ω → Fin j → Actual ι) :=
  ∀ r, ∀ᶠ x in stage, ∀ i, Rapid.Size
    ((scaled d (clock x) (b x)).v i - (scaled d (clock x) (a x)).v i) r ((clock x).val^n)

lemma Covered.smooth (h : Covered P.d a) (n : ℕ) (z : B.G (standard ι) j) :
    NearAt n (raw a z) (cooked n a z) := by
  obtain ⟨L,δ,C,hd,hC,e⟩ := Batch.variation n z
  refine ⟨C,hC,?_⟩
  filter_upwards [h.low L zero_lt_one,h.filtered_error n L,small_clock (Ω:=Ω) hd]
    with x l r t
  exact e (clock x) t _ _ l r

lemma Covered.vary (h : Covered P.d a) (k : Covered P.d b)
    (e : Fine P.d n a b) (z : B.G (standard ι) j) :
    Joint n (shown n a z) (shown n b z) := by
  obtain ⟨L,δ,C,hd,hC,f⟩ := Batch.variation n z
  have he : NearAt n (raw a z) (raw b z) := by
    refine ⟨C,hC,?_⟩
    filter_upwards [h.low L zero_lt_one,e L,small_clock (Ω:=Ω) hd] with x i u v
    exact f (clock x) v _ _ i u
  refine ⟨h.mark _ _,k.mark _ _,?_⟩
  exact ((h.smooth n z).symm.trans (he.trans (k.smooth n z))).congr
    ((h.pick n z).mono fun _ u => u.symm) ((k.pick n z).mono fun _ u => u.symm)

end HaefligerThurston.TorusCalc
