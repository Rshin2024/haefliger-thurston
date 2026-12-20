import AnyWords

/-! The numerical powers that pay for the loss in the small factor. -/
noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric
open HaefligerThurston
open scoped ContDiff


lemma word_conjugation (k r n m : ℕ) (r₀ : 1 ≤ r) (h : m < n) :
    AtScale (fun _ x => ∀ (A : (HaefligerThurston.DimGroup dim) → Prop), (∀ g, A g → gauge g (r+1) ≤ x^2) →
      ∀ g, Bounded A k g → ∀ u, gauge u r ≤ x^n → gauge (g*u*g⁻¹) r ≤ x^m) := by
  obtain ⟨C,hC,hv⟩ := word_low k r
  obtain ⟨K,hK,f⟩ := conjugation (HaefligerThurston.DimSpace dim) r
  apply ((hv.and (small_price C)).and (small_price (K * 3^(r+2)))).map
  rintro _ x hp hu ⟨⟨a,b⟩,c⟩ A ha g hg u hq
  have cap : C*x^2 ≤ 1 := (pay hp hu b (by decide : 0 < 2)).trans (by simp)
  have l := (a A ha g hg).trans cap
  have v := (a A ha g⁻¹ hg.inv).trans cap
  apply le_trans (f g u ((Rapid.gauge_mono u r₀).trans
    (hq.trans (pow_le_one₀ hp.le hu))))
  have z : 1 + gauge g (r+1)+ gauge g⁻¹ (r+1) ≤ 3 := by linarith
  have p : 0 ≤ 1 + gauge g (r+1)+ gauge g⁻¹ (r+1) := by
    linarith [Rapid.gauge_nn g (r+1),Rapid.gauge_nn g⁻¹ (r+1)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p z _) hK) hq
    (Rapid.gauge_nn _ _) (by positivity)).trans (pay hp hu c h)

variable {μ : Measure (HaefligerThurston.DimSpace dim)} {J : ℕ} (P : Collar.Sobolev.Result μ J)

def depth := P.s + (coreDim dim) + 3
lemma depth_ge : P.s + (coreDim dim) ≤ depth P := by unfold depth;omega
lemma depth_core : (coreDim dim) ≤ depth P := by unfold depth;omega

def collarRadius (i : ℕ) : Collar.Radius :=
  ⟨Post.outer i, by
    have k := (stageRadius i).property.1
    have w := (stageWidth i).property.1
    exact ⟨by unfold Post.outer;linarith,stage_inside i⟩⟩

lemma collar_room (i : ℕ) :
    (collarRadius i).val + (stageWidth i).val ≤ (stageRadius (i+1)).val := by
  change (stageRadius i).val + 4*(stageWidth i).val + _ ≤ _
  rw [stage_gap]
  linarith [(stageWidth i).property.1]

def costWidth (n i : ℕ) := P.K n * (stageWidth i).val⁻¹ ^ P.a n

lemma costWidth_pos (n i : ℕ) : 0 < costWidth P n i := by
  have h := (P.positive.2.2.2 n).2
  have a := (stageWidth i).property.1
  unfold costWidth;positivity

def feeWidth (n : ℕ) := P.K n * 2^(6*P.a n)
lemma feeWidth_ge (n : ℕ) : 1 ≤ feeWidth P n :=
  one_le_mul_of_one_le_of_one_le (P.positive.2.2.2 n).2 (one_le_pow₀ (by norm_num))

lemma width_paid (n i : ℕ) : costWidth P n i ≤ feeWidth P n ^ (i+1) :=
  Post.absorb i _ (P.positive.2.2.2 n).2

structure Room (i : ℕ) (x : ℝ) : Prop where
  pos : 0 < x
  cap : x ≤ 1
  star : x^96 ≤ P.star
  low : x^96 ≤ P.cut (coreDim dim)
  cost : costWidth P (coreDim dim) i * x ≤ 1
  input : x^3000 ≤ P.c * (x^96)^17

lemma room : AtScale (Room P) := by
  have e := small_cut P.positive.1
  have a := small_cut P.positive.2.1
  have b := small_cut (P.positive.2.2.2 (coreDim dim)).1
  have c := small_width (P.a (coreDim dim)) (P.K (coreDim dim))
  apply (((e.and a).and b).and c).map
  rintro i x hp hu ⟨⟨⟨e,a⟩,b⟩,c⟩
  have v : x^96 ≤ x := by
    simpa using pow_le_pow_of_le_one hp.le hu (by decide : 1 ≤ 96)
  refine ⟨hp,hu,v.trans a,v.trans b,c,?_⟩
  rw [←pow_mul]
  exact cheap hp hu e (by decide)

lemma Room.second {x : ℝ} {i : ℕ} (d : Room P i x) {a : ℝ} (ha : a ≤ x^3000) :
    costWidth P (coreDim dim) i * a / (x^96)^8 ≤ x^90 := by
  have hx := d.pos
  rw [div_le_iff₀ (by positivity),←pow_mul,←pow_add]
  exact (mul_le_mul_of_nonneg_left ha (costWidth_pos P _ _).le).trans
    (pay hx d.cap d.cost (by decide))

end HaefligerThurston.Dimension
