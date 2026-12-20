import Orbit.PActorEst
import Disproof.SQuant

/-! The grid, rounding scales and the size of the code for one controlled map. -/
noncomputable section
namespace HTOrbit.P.ActorMesh
open Metric

variable {d : Shape}

/-- A finite net with sites inside the ball. Each occupied coordinate bin
contributes one of its points, and empty bins use the origin. -/
theorem probe_grid {R t : ℝ} (hR : 1 ≤ R) (ht : 0 < t) (hu : t ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ (4 * N d * R) / t ∧
      ∃ site : (I d → Fin m) → E d,
        (∀ j, site j ∈ closedBall (0 : E d) R) ∧
        ∀ x ∈ closedBall (0 : E d) R, ∃ j, dist x (site j) ≤ t := by
  have hN : 1 ≤ N d := by
    unfold N
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr d.hn.ne'
  have hn := zero_lt_one.trans_le hN
  obtain ⟨m, hm, bound, q, hq⟩ := HTNegative.probe_quant hR (div_pos ht hn)
    ((div_le_one hn).mpr (hu.trans hN))
  rw [div_div_eq_mul_div, mul_right_comm (4 : ℝ) R (N d)] at bound
  let code : E d → I d → Fin m := fun x i => q (x i)
  have rep (j : I d → Fin m) :
      ∃ y ∈ closedBall (0 : E d) R,
        (∃ x ∈ closedBall (0 : E d) R, code x = j) → code y = j := by
    by_cases h : ∃ x ∈ closedBall (0 : E d) R, code x = j
    · obtain ⟨x, hx, e⟩ := h
      exact ⟨x, hx, fun _ => e⟩
    · exact ⟨0, mem_closedBall_self (zero_le_one.trans hR), fun e => (h e).elim⟩
  let site := fun j => (rep j).choose
  have hs (j) : site j ∈ closedBall (0 : E d) R := (rep j).choose_spec.1
  refine ⟨m, hm, bound, site, hs, ?_⟩
  intro x hx
  refine ⟨code x, ?_⟩
  have he : code (site (code x)) = code x :=
    (rep (code x)).choose_spec.2 ⟨x, hx, rfl⟩
  have coord {y : E d} (hy : y ∈ closedBall (0 : E d) R) (i : I d) : |y i| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le y i).trans (mem_closedBall_zero_iff.mp hy)
  have hdist (i : I d) : dist (x i) (site (code x) i) ^ 2 ≤ (t / N d) ^ 2 := by
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    rw [Real.dist_eq]
    exact hq _ _ (coord hx i) (coord (hs (code x)) i) (congrFun he.symm i)
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left ht.le]
  calc
    _ ≤ ∑ _i : I d, (t / N d) ^ 2 := Finset.sum_le_sum (fun i _ => hdist i)
    _ = N d * (t / N d) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
    _ = t * (t / N d) := by rw [sq, ← mul_assoc, mul_div_cancel₀ _ hn.ne']
    _ ≤ t ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (div_le_self ht.le hN) ht.le

/-- One mesh and one rounding scale for the value and derivative estimates. -/
theorem probe_scales {C X : ℝ} (hC : 1 ≤ C) (hX : 1 ≤ X) :
    ∃ t η : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
      t⁻¹ = (4*C+N d+(N d)^2+2)*X^6 ∧ η⁻¹ = (4*C+N d+(N d)^2+2)*X^12 ∧
      (∀ u : ℝ, 0 ≤ u → u ≤ t →
        2*C*u^2 + N d*η + (N d)^2*η*u ≤ (X^12)⁻¹) ∧
      (∀ u : ℝ, 0 ≤ u → u ≤ t →
        2*C*u + (N d)^2*η ≤ (X^6)⁻¹) := by
  let B := 4*C + N d + (N d)^2 + 2
  let t := (B * X^6)⁻¹
  let η := (B * X^12)⁻¹
  have hN : 0 ≤ N d := by unfold N; positivity
  have hX0 := zero_lt_one.trans_le hX
  have hB : 1 ≤ B := by unfold B; linarith [sq_nonneg (N d)]
  have hB0 := zero_lt_one.trans_le hB
  have h2C : 0 ≤ 2*C := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hη : 0 < η := by unfold η; positivity
  have ht1 : t ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hX))
  have hηt : η ≤ t := inv_anti₀ (by positivity : 0 < B * X^6)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by decide : 6 ≤ 12)) hB0.le)
  have et : B*t = (X^6)⁻¹ := by unfold t; field_simp
  have eη : B*η = (X^12)⁻¹ := by unfold η; field_simp
  have ht2 : t^2 ≤ η := calc
    _ ≤ B*t^2 := le_mul_of_one_le_left (sq_nonneg _) hB
    _ = η := by unfold t η; field_simp
  refine ⟨t, η, ht, ht1, hη, hηt.trans ht1, inv_inv _, inv_inv _, ?_, ?_⟩
  · intro u hu hut
    calc
      _ ≤ 2*C*η + N d*η + (N d)^2*η :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hu hut 2).trans ht2) h2C) le_rfl)
          (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hη.le) (hut.trans ht1))
      _ = (2*C + N d + (N d)^2)*η := by ring
      _ ≤ B*η := mul_le_mul_of_nonneg_right (by unfold B; linarith) hη.le
      _ = _ := eη
  · intro u _ hut
    calc
      _ ≤ 2*C*t + (N d)^2*t :=
        add_le_add (mul_le_mul_of_nonneg_left hut h2C)
          (mul_le_mul_of_nonneg_left hηt (sq_nonneg _))
      _ = (2*C + (N d)^2)*t := (add_mul _ _ _).symm
      _ ≤ B*t := mul_le_mul_of_nonneg_right (by unfold B; linarith) ht.le
      _ = _ := et


/-- The number of scalar coordinates of a first-order jet. -/
abbrev slots (d : Shape) : ℕ := d.n * (d.n + 1)

abbrev ActorCode (d : Shape) (m k : ℕ) :=
  (I d → Fin m) → Option (I d) → I d → Fin k

def actorCode {m k : ℕ} (s : (I d → Fin m) → E d) (q : ℝ → Fin k) (f : D d) :
    ActorCode d m k := fun j a i => q (jet f (s j) a i)

lemma actorCode_card (m k : ℕ) :
    Fintype.card (ActorCode d m k) = k ^ (slots d * m^d.n) := by
  simp only [ActorCode, I, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, slots,
    ← pow_mul]

/-- Pick an actual controlled map in each occupied code class. -/
theorem actor_representatives {C : ℝ} {m k : ℕ} (F : D d → ActorCode d m k) :
    ∃ S : Finset (D d), S.card ≤ k ^ (slots d * m^d.n) ∧ (∀ g ∈ S, ctrl C g) ∧
      ∀ f : D d, ctrl C f → ∃ g ∈ S, F f = F g := by
  classical
  let R := Set.range (fun p : {f : D d // ctrl C f} => F p.val)
  have hs (i : R) : ∃ p : {f : D d // ctrl C f}, F p.val = i.val := i.property
  choose s es using hs
  refine ⟨Finset.univ.image (fun i => (s i).val), ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← actorCode_card (d := d)]
    exact Fintype.card_le_of_injective (Subtype.val : R → ActorCode d m k)
      Subtype.val_injective
  · intro g hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
    exact (s i).property
  intro f hf
  let i : R := ⟨F f, ⟨f, hf⟩, rfl⟩
  exact ⟨(s i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i), (es i).symm⟩

/-- A dimension-dependent exponential bound on the number of quantized maps. -/
theorem probe_count (d : Shape) (B : ℝ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ X : ℝ, 1 ≤ X → ∀ m k : ℕ,
      (m : ℝ) ≤ B * X^6 → (k : ℝ) ≤ B * X^12 →
      ((k^(slots d*m^d.n) : ℕ) : ℝ) ≤ Real.exp (L * X^(6*d.n+1)) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hs : 0 < slots d := Nat.mul_pos d.hn (Nat.succ_pos _)
  refine ⟨(slots d : ℝ) * B^d.n * (12 * B), by positivity, ?_⟩
  intro X hX m k hm hk
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have he : B * X ≤ Real.exp (B * X) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hk' : (k : ℝ) ≤ Real.exp ((12 : ℕ) * (B * X)) := by
    rw [Real.exp_nat_mul]
    calc
      (k : ℝ) ≤ B * X^12 := hk
      _ ≤ B^12 * X^12 := mul_le_mul_of_nonneg_right (le_self_pow₀ hB (by decide)) (by positivity)
      _ = (B * X)^12 := (mul_pow B X 12).symm
      _ ≤ Real.exp (B * X)^12 := pow_le_pow_left₀ (by positivity) he 12
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg k) hk' (slots d*m^d.n)).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (slots d : ℝ) * (B * X^6)^d.n * (12 * (B * X)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) hm d.n)
          (by positivity)) (by positivity)
    _ = (slots d : ℝ) * B^d.n * (12 * B) * X^(6*d.n+1) := by
      rw [mul_pow, ← pow_mul, pow_succ]
      ring

end HTOrbit.P.ActorMesh
