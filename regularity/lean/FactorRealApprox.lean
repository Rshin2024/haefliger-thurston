import FactorRealMass

/-!
# Analytic input for a finite approximation to the low frequencies

Only estimates on the constructed commutator product and its first
approximation to h are requested here. Its inverse and the residual
are derived separately.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff NNReal

variable {I : Type} [Fintype I] [DecidableEq I] (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

def source (h : Jet I) := rep (field h)
def onBall (s : ℕ) (β : ℝ) := {h : Jet I | q μ s 0 h ≤ β}

omit [DecidableEq I] in
lemma source_eq [Nonempty I] (h : Jet I) (hd : ∀ x, ‖fderiv ℝ (field h) x‖ ≤ 1/2) :
    displacement (source h) = field h := by
  let K : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hk : K < 1 := by rw [← NNReal.coe_lt_coe]; change (1:ℝ)/2 < 1; norm_num
  obtain ⟨A,ha,hf,hi⟩ := perturbation (field_smooth h) hk (fun x =>
    (NNReal.coe_le_coe).mp (hd x))
  have hz (x : Space I) (hx : 3 < ‖x‖) : A x = x := by
    rw [ha,field_unit h x (by linarith),add_zero]
  let u := fromHomeo A hf hi hz
  have he : source h = u := rep_eq u (fun x => (ha x).symm)
  rw [he]
  funext x
  rw [displacement_apply]
  change A x - x = _
  rw [ha,add_sub_cancel_left]

structure Approx (s : ℕ) (δ β : ℝ) (L : ℕ → ℝ) where
  first : List (Disk (Space I))
  raw : Jet I → List (Disk (Space I) × Disk (Space I))
  fixed : ∀ h ∈ onBall μ s β, (raw h).map Prod.fst = first
  left : ∀ i, ∀ A ∈ first, N μ s i A ≤ L i * δ^7
  right : ∀ i h, h ∈ onBall μ s β → ∀ t ∈ raw h, N μ s i t.2 ≤ L i * q μ s i h / δ^7
  continuous : ∀ x : Space I, ContinuousOn (fun h => word (raw h) • x) (onBall μ s β)
  inside : ∀ h ∈ onBall μ s β, ∀ x : Space I, 1+δ/8 < ‖x‖ → word (raw h) • x = x
  high : ∀ i h, h ∈ onBall μ s β → mass μ (s+i) (word (raw h)) ≤ L i * q μ s i h
  extra : ∀ i h, h ∈ onBall μ s β →
    mass μ (s+i+1) (word (raw h)) ≤ L i / δ^2 * q μ s i h
  sharp : ∀ i h, h ∈ onBall μ s β →
    orderNorm μ (s+i) (field h - displacement (word (raw h))) ≤
      (1+L i*δ^2) * q μ s i h
  lower : ∀ i h, h ∈ onBall μ s β →
    orderNorm μ (s+i-1) (field h - displacement (word (raw h))) ≤
      L i*δ^2 * q μ s i h

def Approximates (m : ℕ) : Prop :=
  ∃ s₀ : ℕ, ∀ s ≥ s₀, ∃ (d P : ℝ) (L : ℕ → ℝ), 0 < d ∧ 0 < P ∧ (∀ i, 1 ≤ L i) ∧
    ∀ δ, 0 < δ → δ ≤ d → ∃ w : Approx μ s δ (δ^16/P) L, w.first.length = m

/-- Order and embedding constants for the norm of the original field. -/
structure Input (s : ℕ) (L : ℕ → ℝ) where
  c : Calculus μ
  P : ℕ → ℝ
  hP : ∀ i, 1 ≤ P i
  hL : ∀ i, 1 ≤ L i
  high : core I < s
  src : ℝ
  hsrc : 1 ≤ src
  slope : ∀ (v : Jet I) x, ‖fderiv ℝ (field v) x‖ ≤ src * q μ s 0 v
  major : ∀ i (h : Jet I), total μ (s+i) (field h) ≤ P i * q μ s i h

variable {s : ℕ} {L : ℕ → ℝ}

theorem input_exists [Nonempty I] (hs : core I < s) (hl : ∀ i, 1 ≤ L i) :
    Nonempty (Input μ s L) := by
  obtain ⟨c⟩ := calculus_exists μ
  have hB := isCompact_closedBall (0:Space I) 1
  choose P hp h using fun i => total_to_order μ hB subset_rfl (s+i)
  obtain ⟨W,hW,hw⟩ := low_source μ
  have major (i : ℕ) (v : Jet I) : total μ (s+i) (field v) ≤ P i * q μ s i v := by
    rw [q_eq]
    exact h i (field v) (field_smooth v) (field_supported v)
  refine ⟨⟨c,P,hp,hl,hs,W * P 0,one_le_mul_of_one_le_of_one_le hW (hp 0),?_,major⟩⟩
  intro v x
  rw [mul_assoc]
  exact (hw.deriv (field_smooth v) (field_unit v).two x).trans
    (mul_le_mul_of_nonneg_left ((total_mono μ (by unfold core at hs; omega : 2*bottom I ≤ s+0)
      _).trans (major 0 v)) (zero_le_one.trans hW))

variable {μ}

namespace Input
variable (z : Input μ s L)

def Z (i : ℕ) := z.c.K (s+i) * (z.c.K (s+i) * L i + z.P i)

lemma Z_one (i : ℕ) : 1 ≤ z.Z i := by
  have hk := z.c.hK (s+i)
  exact one_le_mul_of_one_le_of_one_le hk
    ((z.hP i).trans (le_add_of_nonneg_left
      (mul_nonneg (zero_le_one.trans hk) (zero_le_one.trans (z.hL i)))))

def guard := z.src + z.c.W * (z.P 0 + L 0 + z.c.K s * L 0 + z.Z 0)

lemma guard_one : 1 ≤ z.guard := by
  have h := z.hP 0
  have k := z.hL 0
  have l := z.c.hK s
  have hW := z.c.hW
  have hZ := z.Z_one 0
  apply z.hsrc.trans
  exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hW)
    (by linarith [mul_nonneg (zero_le_one.trans l) (zero_le_one.trans k)]))

structure Small (δ β : ℝ) : Prop where
  pos : 0 < δ
  upper : δ ≤ 1/2
  cap : z.guard * β ≤ δ^4

lemma admissible (P : ℝ) (hp : 0 < P) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ, 0 < δ → δ ≤ d → z.Small δ (δ^16/P) := by
  have hg := zero_lt_one.trans_le z.guard_one
  refine ⟨min (1/2) (P/z.guard),lt_min (by norm_num) (by positivity),?_⟩
  intro δ hd he
  have hu := he.trans (min_le_left _ _)
  have hv := (le_div_iff₀ hg).mp (he.trans (min_le_right _ _))
  refine ⟨hd,hu,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hp]
  have hl : δ^16 ≤ δ^5 := pow_le_pow_of_le_one hd.le (by linarith) (by decide)
  apply (mul_le_mul_of_nonneg_left hl hg.le).trans
  linarith only [mul_le_mul_of_nonneg_left hv (pow_nonneg hd.le 4)]

end Input
end HaefligerThurston.Factor.Concrete
