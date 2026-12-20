import FirstOrder.SClock
import FirstOrder.SJoin

/-! # One choice of physical charts for all endpoint injections -/
noncomputable section
namespace HTFirst.S
open FiniteTransport Filter Metric FiniteOrderTools.Assembly

variable {n : ℕ} {I T D : Type} {δ : ℝ} {P : I × T → ℝ}
  {Q : I × D → ℝ} {u : Site n I T}

theorem Reserve.safe (R : Reserve P δ u) : Safe P u := by
  have hb (s : I × T) : u.l s * P s ≤ R.B s := by
    have h := mul_le_of_le_one_left (R.big s).1.le (R.tiny s).2.1.le
    linarith only [R.margin s, h, (R.big s).1]
  refine ⟨R.pos, ?_, fun s => (add_le_add_right (hb s) _).trans (R.big s).2.2, ?_⟩
  · intro i a b hab
    exact (R.sep i hab).mono (closedBall_subset_closedBall (hb (i,a)))
      (closedBall_subset_closedBall (hb (i,b)))
  · intro a ha
    filter_upwards [R.decay a ha] with s hs
    have h := mul_le_of_le_one_right (R.tiny s).1.le (R.big s).2.1
    linarith only [R.margin s, h, hs, ha]

def Site.along (u : Site n I T) (e : D ↪ T) : Site n I D :=
  ⟨fun z => u.c (z.1, e z.2), fun z => u.l (z.1, e z.2)⟩

def Reserve.along (R : Reserve P δ u) (e : D ↪ T)
    (hq : ∀ z, Q z ≤ P (z.1, e z.2)) : Reserve Q δ (u.along e) where
  B z := R.B (z.1, e z.2)
  ε z := R.ε (z.1, e z.2)
  big z := R.big (z.1, e z.2)
  tiny z := R.tiny (z.1, e z.2)
  sep i _ _ h := R.sep i (e.injective.ne h)
  decay a ha := by
    have hi : Function.Injective (fun z : I × D => (z.1, e z.2)) := by
      intro x y h
      exact Prod.ext (congrArg (@Prod.fst I T) h) (e.injective (congrArg (@Prod.snd I T) h))
    exact hi.tendsto_cofinite.eventually (R.decay a ha)
  pos z := R.pos (z.1, e z.2)
  margin z := (mul_le_mul_of_nonneg_left (hq z) (R.pos (z.1, e z.2)).le).trans
    (R.margin (z.1, e z.2))

/-- The same integer address list works for all rows. -/
theorem addresses (T : Type) [Countable T] : ∃ q : T → ℕ, Address.Separated q := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat T
  refine ⟨fun t => 10 * f t, ?_⟩
  intro i j hij
  have := hf.ne hij
  dsimp
  omega

theorem arrange [Countable I] [Countable T] (C : Clock n I δ) (hd : 0 < δ)
    (hP : ∀ s, 1 ≤ P s) (q : T → ℕ) (hq : Address.Separated q) :
    ∃ μ : I × T → ℝ, Nonempty (Reserve P δ
       (located C.e C.step (fun a => (q a : ℝ)) μ)) := by
  obtain ⟨ε, hp, hc, hsmall⟩ :=
    small_positive (I × T) (min (1/2) (δ/2)) (lt_min (by norm_num) (half_pos hd))
  let R (s : I × T) := radius (C.step s.1) (q s.2)
  let B (s : I × T) := C.step s.1 * R s / 16
  let μ (s : I × T) := ε s * (C.step s.1 / 16) / 64 / P s
  have hR (s : I × T) : 0 < R s := radius_pos _ _
  have hp' (s) : 0 < P s := zero_lt_one.trans_le (hP s)
  have hμ (s) : 0 < μ s :=
    div_pos (div_pos (mul_pos (hp _) (div_pos (C.pos _) (by norm_num))) (by norm_num)) (hp' _)
  refine ⟨μ, ⟨⟨B, ε, ?_, ?_, ?_, hsmall, fun s => mul_pos (hR s) (hμ s), ?_⟩⟩⟩
  · intro s
    have hR1 : R s ≤ 1 := radius_le_one (C.pos _).le (Nat.cast_nonneg _)
    have hpB : 0 < B s := div_pos (mul_pos (C.pos _) (hR s)) (by norm_num)
    have hstep := mul_le_of_le_one_left (hR s).le (C.le s.1)
    have hB1 : B s ≤ 1 := by unfold B; linarith
    refine ⟨hpB, hB1, ?_⟩
    change ‖R s • C.e‖ + B s ≤ 2
    rw [norm_smul, Real.norm_of_nonneg (hR s).le, C.he]
    linarith
  · intro s
    have h1 := (hc s).trans (min_le_left _ _)
    have h2 := (hc s).trans (min_le_right _ _)
    exact ⟨hp s, by linarith, by linarith⟩
  · exact fun i => reserve_pairwise C.he (C.pos i) (C.le i) hq
  · intro s
    change R s * μ s * P s ≤ ε s * B s / 64
    rw [mul_assoc]
    unfold μ B
    rw [div_mul_cancel₀ _ (hp' s).ne']
    exact le_of_eq (by ring)

/-- Along two injective endpoint restrictions, the reserved scales and
address spacings survive. Both layouts link by the same physical sweeps. -/
theorem link_along (C : Clock n I δ) (q : T → ℕ) (hq : Address.Separated q)
    (μ : I × T → ℝ)
    (R : Reserve P δ (located C.e C.step (fun a => (q a : ℝ)) μ))
    (s t : D ↪ T) (hQ : ∀ z, 1 ≤ Q z)
    (hs : ∀ z, Q z ≤ P (z.1, s z.2)) (ht : ∀ z, Q z ≤ P (z.1, t z.2)) :
    Link Q ((located C.e C.step (fun a => (q a : ℝ)) μ).along s)
           ((located C.e C.step (fun a => (q a : ℝ)) μ).along t) := by
  let a : Address.Addresses D := ⟨q ∘ s, q ∘ t,
    fun i j h => hq _ _ (s.injective.ne h), fun i j h => hq _ _ (t.injective.ne h)⟩
  exact join C hQ a (fun z => μ (z.1,s z.2)) (fun z => μ (z.1,t z.2))
    (R.along s hs) (R.along t ht)

end HTFirst.S

