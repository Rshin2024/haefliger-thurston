import EvaluationCongruence

/-!
# Finite coordinate flow polynomial and its two-sided formal inverse

The parameter z denotes the full displacement scale, T^D in the manuscript.
No quotient by this scale is used. Logarithms are computed by finitely many
iterations, each gaining a full factor of z. All expressions are differential
polynomials, and commute with the jet substitutions of Evaluation.
-/
noncomputable section
namespace HaefligerThurston.Evaluation

variable {ι A B : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing B]
  [Algebra ℚ A] [Algebra ℚ B] {C : Chart ι A} {D : Chart ι B}

def coef (n : ℕ) : ℚ := (-1)^n / (n.factorial : ℚ)
@[simp] lemma coef_zero : coef 0 = 1 := by norm_num [coef]
@[simp] lemma coef_one : coef 1 = -1 := by norm_num [coef]

def taylor (C : Chart ι A) (z : A) (n : ℕ) (U : ι → A) (f : A) :=
  ∑ k ∈ Finset.range n, z^k * (coef k • op C U k f)

def nonlinear (C : Chart ι A) (z : A) (n : ℕ) (U : ι → A) (i : ι) :=
  ∑ k ∈ Finset.range n, z^k * (coef (k+2) • op C U (k+2) (C.coord i))

/-- Normalized displacement of the coordinate exponential with n nonlinear terms. -/
def disp (C : Chart ι A) (z : A) (n : ℕ) (U : ι → A) (i : ι) :=
  z * nonlinear C z n U i - U i

/-- m iterations give m orders of the normalized logarithm. -/
def log (C : Chart ι A) (z : A) (n : ℕ) (V : ι → A) : ℕ → ι → A
  | 0 => 0
  | m+1 => fun i => z * nonlinear C z n (log C z n V m) i - V i

theorem coordinate (C : Chart ι A) (z : A) (n : ℕ) (U : ι → A) (i : ι) :
    taylor C z (n+2) U (C.coord i) = C.coord i + z * disp C z n U i := by
  rw [taylor, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, coef_zero, coef_one, pow_zero, pow_one, op_zero, one_smul, one_mul,
    neg_smul, show op C U 1 (C.coord i) = U i from act_coord C U i]
  have e : (∑ k ∈ Finset.range n, z^(k+2) * (coef (k+2) • op C U (k+2) (C.coord i))) =
      z^2 * nonlinear C z n U i := by
    simp only [nonlinear, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]; ring
  rw [e, disp]
  ring

variable {z : A} {U V : ι → A} {n m : ℕ}

lemma nonlinear_close (hz : Flat C z) (h : Close z m U V) (n : ℕ) :
    Close z m (nonlinear C z n U) (nonlinear C z n V) := by
  intro i
  exact Cong.sum fun k _ => (Cong.refl _ _ _).mul
    ((op_close hz h (k+2) (Cong.refl _ _ _)).smul _)

lemma disp_close (hz : Flat C z) (h : Close z m U V) (n : ℕ) :
    Close z m (disp C z n U) (disp C z n V) :=
  fun i => ((Cong.refl _ _ z).mul (nonlinear_close hz h n i)).sub (h i)

lemma log_close (hz : Flat C z) (h : Close z m U V) (n l : ℕ) :
    Close z m (log C z n U l) (log C z n V l) := by
  induction l with
  | zero => exact fun i => Cong.refl _ _ _
  | succ l ih => exact fun i => ((Cong.refl _ _ z).mul (nonlinear_close hz ih n i)).sub (h i)

lemma log_step (hz : Flat C z) (n m : ℕ) (V : ι → A) :
    Close z m (log C z n V (m+1)) (log C z n V m) := by
  induction m with
  | zero => exact fun _ => Cong.zero _ _ _
  | succ m ih => exact fun i => (nonlinear_close hz ih n i).gain.sub (Cong.refl _ _ _)

/-- Matching the desired normalized displacement. -/
theorem disp_log (hz : Flat C z) (n m : ℕ) (V : ι → A) :
    Close z m (disp C z n (log C z n V m)) V := by
  intro i
  obtain ⟨w, hw⟩ := log_step hz n m V i
  refine ⟨w, ?_⟩
  rw [←hw, disp]
  change _ = z * nonlinear C z n (log C z n V m) i - V i - _
  ring

/-- Every solution modulo z^m agrees with the explicit logarithm there.
The exponent in the conclusion is unchanged after normalization. -/
theorem log_unique (hz : Flat C z) (h : Close z m (disp C z n U) V) :
    Close z m (log C z n V m) U := by
  induction m with
  | zero => exact fun _ => Cong.zero _ _ _
  | succ m ih =>
    have g := ih (fun i => (h i).weaken (Nat.le_succ _))
    intro i
    have e := (nonlinear_close hz g n i).gain.sub (h i).symm
    rw [disp, sub_sub_cancel] at e
    exact e

theorem log_disp (hz : Flat C z) (n m : ℕ) (U : ι → A) :
    Close z m (log C z n (disp C z n U) m) U :=
  log_unique hz (fun _ => Cong.refl _ _ _)

theorem coord_log (hz : Flat C z) (n m : ℕ) (V : ι → A) (i : ι) :
    Cong z (m+1) (taylor C z (n+2) (log C z n V m) (C.coord i))
      (C.coord i + z * V i) := by
  rw [coordinate]
  exact (Cong.refl _ _ _).add (disp_log hz n m V i).gain

lemma nonlinear_mem {I : Ideal A} (h : ∀ i, U i ∈ I) (C : Chart ι A)
    (z : A) (n : ℕ) (i : ι) : nonlinear C z n U i ∈ I := by
  unfold nonlinear
  refine I.sum_mem fun k _ => I.mul_mem_left _ ?_
  rw [Algebra.smul_def]
  exact I.mul_mem_left _ (op_mem h (k+1) _)

theorem log_mem {I : Ideal A} (h : ∀ i, V i ∈ I) (C : Chart ι A)
    (z : A) (n m : ℕ) : ∀ i, log C z n V m i ∈ I := by
  induction m with
  | zero => exact fun _ => I.zero_mem
  | succ m ih => exact fun i => I.sub_mem (I.mul_mem_left _ (nonlinear_mem ih C z n i)) (h i)

omit [Fintype ι] in
lemma DiffMap.smul (φ : DiffMap C D) (q : ℚ) (x : A) :
    φ.hom (q • x) = q • φ.hom x :=
  map_smul φ.hom.toAddMonoidHom.toRatLinearMap q x

theorem DiffMap.taylor_map (φ : DiffMap C D) (z : A) (n : ℕ) (U : ι → A) (f : A) :
    φ.hom (taylor C z n U f) = taylor D (φ.hom z) n (φ.hom ∘ U) (φ.hom f) := by
  simp only [taylor, map_sum, map_mul, map_pow, φ.smul, φ.op_map]

lemma DiffMap.nonlinear_map (φ : DiffMap C D) (z : A) (n : ℕ) (U : ι → A) (i : ι) :
    φ.hom (nonlinear C z n U i) = nonlinear D (φ.hom z) n (φ.hom ∘ U) i := by
  simp only [nonlinear, map_sum, map_mul, map_pow, φ.smul, φ.op_map, φ.coord]

theorem DiffMap.log_map (φ : DiffMap C D) (z : A) (n m : ℕ) (V : ι → A) :
    φ.hom ∘ log C z n V m = log D (φ.hom z) n (φ.hom ∘ V) m := by
  induction m with
  | zero => funext i; exact map_zero _
  | succ m ih =>
    funext i
    rw [Function.comp_apply, log, map_sub, map_mul, φ.nonlinear_map, ih, log]
    rfl
end HaefligerThurston.Evaluation
