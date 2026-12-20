import FiniteCritical.LowWord
import FiniteCritical.Control

/-! Turn the smooth estimates into a finite word on actual permutations. -/
noncomputable section
namespace Critical.Low
open FiniteOrderTools.Rapid Metric MeasureTheory Equiv
open scoped ContDiff

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {R a b : ℝ}

lemma as_actor {u : Diff E} (hu : Inside u.val R) : Actor R u.val :=
  ⟨fun x hx => hu x (by simpa only [mem_closedBall_zero_iff,not_le] using hx),
    smooth u,smooth u⁻¹⟩

lemma as_small {u : Diff E} (hu : Inside u.val R) (s : Size (move u) r a) :
    Small r R a u.val :=
  ⟨(as_actor (u:=u) hu).supp,(smooth u).of_le (by simp),(smooth u⁻¹).of_le (by simp),s⟩

lemma disp_supported {u : Perm E} (hu : Small r R a u) :
    Holds ((u : E → E) - id) R := by
  intro x hx
  have h := hu.supp x (by simpa only [mem_closedBall_zero_iff,not_le] using hx)
  exact sub_eq_zero.mpr h

lemma word_perm (xs : List J) (f l : J → Diff E) :
    Word.word xs (fun j => (f j).val) (fun j => (l j).val) =
      (Word.word xs f l).val := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [Word.word_cons,Word.word_cons,ih]
    rfl

/-- The factors consist of fixed smooth actors and moving smooth entries.
All constants and the fixed entries are chosen before p and ε. -/
theorem approximate [Fintype J] [ProperSpace E] [Nontrivial E] (S : Fields J E)
    (r : ℕ) (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ (F : J → Perm E) (C c : ℝ), 1 ≤ C ∧ 0 < c ∧ (∀ j, Actor 1 (F j)) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ p : E → E,
        ContDiff ℝ ∞ p → Holds p (9/32) → Size p (r+2) (a*ε) →
        ∃ L : J → Perm E, (∀ j, Small r (9/32) (C*ε) (L j)) ∧
          Actor (3/8) (Word.word (order J) F L) ∧
          Size (((Word.word (order J) F L : Perm E) : E → E) - id - p) r (b*ε) := by
  obtain ⟨K,hK⟩ := S.control r ha
  obtain ⟨τ,D,d⟩ := choose_step r (Fintype.card J) hK.ge hb
  have sk := D.seed.trans (by norm_num : (1:ℝ)/32 ≤ 1/2)
  obtain ⟨f,hf,fe⟩ := hK.stationary D.pos sk
  have ht := D.pos
  refine ⟨fun j => (f j).val, K/τ, τ^2, ?_, by positivity, fun j =>
    as_actor (u:=f j) (hf j).inside, ?_⟩
  · rw [le_div_iff₀ ht,one_mul]
    exact D.tiny.trans D.big
  intro ε hε e p hp hs sp
  obtain ⟨l,hl,sl⟩ := hK.dynamics ht sk fe hp hs hε e sp
  refine ⟨fun j => (l j).val,?_,?_,?_⟩
  · intro j
    apply as_small (u:=l j) (hl j).inside
    exact grow (hl j).bound (by omega) (le_of_eq (by ring))
  · rw [word_perm]
    exact as_actor (u:=Word.word (order J) f l) (word_support D hf hl _)
  · rw [word_perm]
    have sz := word_error D hf hl hε e (order J) (order_length J).le
    rw [order_length,total_sum sl] at sz
    exact grow sz le_rfl (mul_le_mul_of_nonneg_right d hε)

lemma bump_exists [HasContDiffBump E] (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ φ : ContDiffBump (0:E), φ.rOut < 1/32 ∧ a*φ.rOut ≤ b := by
  let t := min (1/64:ℝ) (b/(a+1))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨⟨t/2,t,by positivity,by linarith⟩,?_,?_⟩
  · exact (min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/64 < 1/32)
  · have hu := (le_div_iff₀ (by linarith : 0 < a+1)).mp
      (show t ≤ b/(a+1) from min_le_right _ _)
    change a*t ≤ b
    linarith

/-- The top bound on the approximating word is independent of the desired lower error. -/
theorem approximate_input [Fintype J] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (S : Fields J E)
    (r : ℕ) (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ (F : J → Perm E) (C c : ℝ), 1 ≤ C ∧ 0 < c ∧ (∀ j, Actor 1 (F j)) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ Y : Perm E, Small (r+1) (1/4) (a*ε) Y →
        ∃ L : J → Perm E, (∀ j, Small (r+1) (9/32) (C*ε) (L j)) ∧
          Small (r+1) (3/8) ((a+1)*ε) (Word.word (order J) F L) ∧
          Size (((Y : E → E) - id) -
            (((Word.word (order J) F L : Perm E) : E → E) - id)) r (b*ε) := by
  let : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  obtain ⟨φ,hφ,hw⟩ := bump_exists (E:=E) ha (by positivity : 0 < b/2)
  obtain ⟨A,hA,H⟩ := smear_high (F:=E) μ φ (r+1+2)
  have hA' := zero_le_one.trans hA
  obtain ⟨F,C,c,hC,hc,hf,w⟩ := approximate S (r+1)
    (mul_nonneg hA' ha) (by positivity : 0 < min 1 (b/2))
  refine ⟨F,C,c,hC,hc,hf,?_⟩
  intro ε hε e Y hy
  let y := (Y : E → E) - id
  let p := smear μ φ y
  have hreg : ContDiff ℝ (r+1 : ℕ) y := hy.regular.sub contDiff_id
  have hsup : Holds y (1/4) := disp_supported hy
  have hp : ContDiff ℝ ∞ p := smear_smooth μ φ hreg.continuous
  have hps : Holds p (9/32) :=
    fun x hx => smear_support μ φ hsup x (by linarith)
  have hph : Size p (r+1+2) (A*a*ε) := by
    rw [mul_assoc]
    exact H y _ hreg.continuous (fun x => (hy.size x).value)
  obtain ⟨L,hl,hwrd,sw⟩ := w ε hε e p hp hps hph
  let u := ((Word.word (order J) F L : Perm E) : E → E) - id
  have hu : ContDiff ℝ (r+1 : ℕ) u :=
    (hwrd.regular.sub contDiff_id).of_le (by simp)
  have hp1 : ContDiff ℝ (r+1 : ℕ) p := hp.of_le (by simp)
  have hs : Size (u-p) (r+1) (min 1 (b/2)*ε) := sw
  refine ⟨L,hl,⟨hwrd.supp,hwrd.regular.of_le (by simp),hwrd.back.of_le (by simp),?_⟩,?_⟩
  · have sp : Size p (r+1) (a*ε) := smear_size μ φ hreg hsup.compact hy.size
    have h := size_add (f:=u-p) (hu.sub hp1) hp1 hs sp
    rw [sub_add_cancel] at h
    apply grow h le_rfl
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (1:ℝ) (b/2)]) hε
  · have err : Size (y-p) r (a*ε*φ.rOut) :=
      smear_error μ φ hreg hsup.compact hy.size
    have le := Nat.le_succ r
    have h := size_sub (f:=y-p) (g:=u-p)
      (Calculus.lower (hreg.sub hp1) le) (Calculus.lower (hu.sub hp1) le)
      err (grow hs le le_rfl)
    rw [sub_sub_sub_cancel_right] at h
    apply grow h le_rfl
    rw [mul_right_comm a ε,← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_right (1:ℝ) (b/2)]) hε

end Critical.Low
