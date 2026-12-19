import HigherRealTorusRing

/-! Coefficientwise support and the two chart maps on all jet families. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Smooth Prefix.Phase MvPolynomial Metric

variable {ι J : Type} [Fintype ι] {b : Frame ι} {c : Space ι} {r R : ℝ}

abbrev site (I : Ideal (Fun ι)) (J : Type) :=
  Jets.fields ι (Jets.lifted I (Vars ι J))

lemma site_iff (I : Ideal (Fun ι)) (X : ι → A ι J) :
    X ∈ site I J ↔ ∀ i m, coeff m (X i) ∈ I := by
  change (∀ i, X i ∈ Ideal.map C I) ↔ _
  simp only [mem_map_C_iff]

lemma site_mono {I K : Ideal (Fun ι)} (h : I ≤ K) : site I J ≤ site K J :=
  fun X e => (site_iff _ X).mpr fun i m => h ((site_iff _ X).mp e i m)

def op (J : Type) (u : Fun ι →ₗ[ℚ] Fun ι) :
    (ι → A ι J) →ₗ[ℚ] ι → A ι J := (spread u).compLeft ι

lemma op_coeff (u : Fun ι →ₗ[ℚ] Fun ι) (X : ι → A ι J) (i : ι) (m : Vars ι J →₀ ℕ) :
    coeff m (op J u X i) = u (coeff m (X i)) := spread_coeff _ _ _

variable (b c) (hr : 0 < r) (h : r < rad b)

def localize (J : Type) := op J (read b c hr h)
def periodize (J : Type) := op J (wrap b c hr h)

lemma localize_coeff (X : ι → A ι J) (i : ι) (m : Vars ι J →₀ ℕ) :
    coeff m (localize b c hr h J X i) = read b c hr h (coeff m (X i)) := op_coeff _ _ _ _

lemma periodize_coeff (X : ι → A ι J) (i : ι) (m : Vars ι J →₀ ℕ) :
    coeff m (periodize b c hr h J X i) = wrap b c hr h (coeff m (X i)) := op_coeff _ _ _ _

lemma periodize_per (X : ι → A ι J) : periodize b c hr h J X ∈ fields b J := by
  intro i
  apply (fixed_iff _).mpr
  intro m
  rw [periodize_coeff]
  exact wrap_periodic _ _ _ _ _

variable {b c} {X Y : ι → A ι J}

lemma periodize_mem (hx : X ∈ site (disk c r) J) :
    periodize b c hr h J X ∈ site (support b (closedBall (π b c) r)) J := by
  apply (site_iff _ _).mpr
  intro i m
  rw [periodize_coeff]
  exact wrap_mem _ _ ((site_iff _ _).mp hx i m)

lemma localize_mem (hx : X ∈ site (support b (closedBall (π b c) r)) J) :
    localize b c hr h J X ∈ site (disk c r) J := by
  apply (site_iff _ _).mpr
  intro i m
  rw [localize_coeff]
  exact read_mem _ _ ((site_iff _ _).mp hx i m)

lemma periodize_localize (hp : X ∈ fields b J)
    (hx : X ∈ site (support b (closedBall (π b c) r)) J) :
    periodize b c hr h J (localize b c hr h J X) = X := by
  funext i;apply MvPolynomial.ext;intro m
  rw [periodize_coeff,localize_coeff]
  exact wrap_read _ _ ((site_iff _ _).mp hx i m) ((fixed_iff _).mp (hp i) m)

lemma localize_periodize (hx : X ∈ site (disk c r) J) :
    localize b c hr h J (periodize b c hr h J X) = X := by
  funext i;apply MvPolynomial.ext;intro m
  rw [localize_coeff,periodize_coeff]
  exact read_wrap _ _ ((site_iff _ _).mp hx i m)

lemma periodize_equal (hR : R < rad b) (hR₀ : 0 < R)
    (hx : X ∈ site (disk c r) J) (hy : X ∈ site (disk c R) J) :
    periodize b c hr h J X = periodize b c hR₀ hR J X := by
  funext i;apply MvPolynomial.ext;intro m
  rw [periodize_coeff,periodize_coeff]
  apply Subtype.ext
  rw [wrap_eq _ _ _ _ ((site_iff _ _).mp hx i m),wrap_eq _ _ _ _ ((site_iff _ _).mp hy i m)]

include h in
lemma zero_of_support (hp : X ∈ fields b J)
    (hx : X ∈ site (support b (closedBall (π b c) r)) J)
    (he : ∀ i m y, dist y c < rad b → (coeff m (X i)).val y = 0) :
    X = 0 := by
  funext i;apply MvPolynomial.ext;intro m
  rw [Pi.zero_apply,coeff_zero]
  apply Subtype.ext;funext x
  by_cases ht : π b x ∈ closedBall (π b c) r
  · obtain ⟨y,hy,hd⟩ := lift_closed b h (mem_closedBall.mp ht)
    rw [← same_fiber ((fixed_iff _).mp (hp i) m) hy,he i m y (hd.trans_lt h)]
    rfl
  · exact off ((site_iff _ _).mp hx _ _) ht

end HaefligerThurston.TorusJets
