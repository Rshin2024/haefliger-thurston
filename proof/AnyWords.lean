import AnyScale

/-! Bounds for all words of a prescribed finite length on one support ball. -/
noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric
open HaefligerThurston
open scoped ContDiff

variable {A D : (HaefligerThurston.DimGroup dim) → Prop} {g h : (HaefligerThurston.DimGroup dim)} {j k n i : ℕ} {ρ x : ℝ}

lemma widen {k : ℕ} (p : Bounded A k g) (a : ∀ y, A y → D y) :
    Bounded D k g := by
  induction p with
  | one => exact .one
  | var h => exact .var (a _ h)
  | mul _ _ u v => exact .mul u v
  | inv _ u => exact u.inv
  | mono _ h u => exact u.mono h

lemma supported_word (p : Bounded A k g) (a : ∀ y, A y → Inside y.val ρ) :
    Inside g.val ρ := by
  induction p with
  | one => exact fun _ _ => rfl
  | var h => exact a _ h
  | mul _ _ u v => exact (u.mul v).enlarge (max_le le_rfl le_rfl)
  | inv _ u => exact u.inv
  | mono _ _ u => exact u

lemma conjugate_word (p : Bounded A k g) (q : Bounded A j h) :
    Bounded A (k+j+k) (g*h*g⁻¹) := (p.mul q).mul p.inv

lemma word_low (k n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ AtScale (fun _ x =>
      ∀ (A : (HaefligerThurston.DimGroup dim) → Prop), (∀ g, A g → gauge g (n+1) ≤ x^2) →
        ∀ g, Bounded A k g → gauge g (n+1) ≤ C * x^2) := by
  let C := ((k:ℝ)+1) * wordCost n
  have p := wordCost_ge n
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by simp) p
  refine ⟨C,hC,(small_price C).map ?_⟩
  intro _ x hp hu he A a g h
  obtain ⟨l,hl,rfl,d⟩ := letters h
  apply (list_bound l hl d (a:=x^2) (M:=x^2)
    (fun g hg => ⟨(Rapid.gauge_mono g (by omega : 1 ≤ n+1)).trans (a _ hg),a _ hg⟩)
    (by positivity) le_rfl (pay hp hu he (by decide : 0 < 2) |>.trans (by simp))).trans
  unfold C
  gcongr;linarith

variable (μ : Measure (HaefligerThurston.DimSpace dim)) [μ.IsAddHaarMeasure]

theorem word_high (k : ℕ) :
    ∃ L : ℕ → ℝ, (∀ n, 1 ≤ L n) ∧ AtScale (fun _ x =>
      ∀ (A : (HaefligerThurston.DimGroup dim) → Prop), (∀ g, A g → inBall g ∧ gauge g (coreDim dim) ≤ x^2) →
        ∀ g, Bounded A k g → ∀ n ≥ (coreDim dim), ∀ B : ℝ, 0 ≤ B →
        (∀ y, A y → sob μ n y ≤ B) → sob μ n g ≤ L n * B) := by
  obtain ⟨c⟩ := Factor.Concrete.calculus_exists μ
  obtain ⟨D,hD,e⟩ := sob_of_gauge μ (coreDim dim)
  let W := c.W * (mult c (coreDim dim) k * D)
  refine ⟨fun n => mult c n k,fun _ => mult_ge ..,(small_price W).map ?_⟩
  intro _ x hp hu he A a g t n hn B hB H
  have v : c.W * (mult c (coreDim dim) k * (D * x^2)) ≤ 1 := by
    have b : W*x^2 ≤ x^0 := pay hp hu he (by decide)
    rw [pow_zero] at b
    unfold W at b
    simpa only [mul_assoc] using b
  have hk : k ≤ 2^k := Nat.lt_two_pow_self.le
  apply expressions c hn (show 0 ≤ D*x^2 by positivity) hB v t hk
  intro y hy
  obtain ⟨m,l⟩ := a _ hy
  exact ⟨m,(e y m).trans (mul_le_mul_of_nonneg_left l (by positivity)),H _ hy⟩

end HaefligerThurston.Dimension
