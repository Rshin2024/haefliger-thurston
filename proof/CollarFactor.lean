import CollarTame

/-!
# Transfer of the unit-ball commutator estimate to a shrinking collar

The width J, derivative-index function and the powers 17 and 8 are
preserved. Only the initial fixed smallness order, constants and
allowed scale are adjusted. The same list works at every order.
-/

noncomputable section
namespace HaefligerThurston.Collar
open Rapid Summation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {J : ℕ} {g : Diff E} {d : ℝ}

def order (P : Estimate E 1 J) := max P.s (P.index 1)
def threshold (P : Estimate E 1 J) :=
  min P.c (1/P.C 1) / 3^(order P)
def limit (P : Estimate E 1 J) :=
  min P.star (min (P.cut 1) (min 1 (1/P.C 1)))
def extent (P : Estimate E 1 J) := max 2 P.outer
lemma extent_ge (P : Estimate E 1 J) : 2 ≤ extent P := le_max_left _ _

variable (P : Estimate E 1 J)

lemma threshold_pos : 0 < threshold P := by
  have h := (P.positive.2.2 1).2
  exact div_pos (lt_min P.positive.1 (by positivity)) (by positivity)

lemma limit_pos : 0 < limit P := by
  obtain ⟨hk,hl⟩ := P.positive.2.2 1
  exact lt_min P.positive.2.1 (lt_min hk (lt_min zero_lt_one (by positivity)))

lemma small_after_scale (r : Radius) (h : gauge g (order P) ≤ threshold P*d^17)
    {i : ℕ} (hi : i ≤ order P) :
    gauge (shrink E r g) i ≤ min P.c (1/P.C 1) * d^17 := by
  apply (gauge_mono _ hi).trans
  apply (shrink_gauge r g _).trans
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (3:ℝ)^(order P))).trans
  exact le_of_eq (by unfold threshold;field_simp)

def unitEntry (P : Estimate E 1 J) (r : Radius) (g : Diff E) (d : ℝ) (z : Diff E × Diff E) :=
  Inside z.1.val (extent P) ∧ Inside z.2.val (extent P) ∧
  gauge z.1 1 ≤ 1 ∧ gauge z.2 1 ≤ 1 ∧
  ∀ n, d ≤ P.cut n → gauge z.1 n ≤ P.C n * d ∧
    gauge z.2 n ≤ P.C n * gauge (shrink E r g) (P.index n) / d^8

lemma at_unit (r : Radius) (hg : Inside g.val r.val) (hd : 0 < d) (hu : d ≤ limit P)
    (h : gauge g (order P) ≤ threshold P*d^17) :
    ∃ w : Word (Diff E), w.length ≤ J ∧ val w = shrink E r g ∧ ∀ z ∈ w, unitEntry P r g d z := by
  rw [limit, le_min_iff,le_min_iff,le_min_iff] at hu
  have h₀ := small_after_scale P r h (le_max_left _ _)
  have h₁ := small_after_scale P r h (le_max_right _ _)
  have hsmall := h₀.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hd.le _))
  obtain ⟨w,l,v,e⟩ := P.factor _ (by simpa using shrink_inside r hg) d hd hu.1 hsmall
  refine ⟨w,l,v,?_⟩
  intro z hz
  obtain ⟨a,b,f⟩ := e z hz
  obtain ⟨i,j⟩ := f 1 hu.2.1
  refine ⟨fun x hx => a x ((le_max_right _ _).trans_lt hx),
    fun x hx => b x ((le_max_right _ _).trans_lt hx),?_,?_,f⟩
  · exact i.trans (by rw [mul_comm]; exact (le_div_iff₀ (P.positive.2.2 1).2).mp hu.2.2.2)
  · have hc := (P.positive.2.2 1).2
    have hb := h₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hd.le _))
    apply j.trans
    rw [div_le_iff₀ (by positivity : 0 < d^8),one_mul]
    apply (mul_le_mul_of_nonneg_left hb hc.le).trans
    rw [← mul_assoc, mul_one_div_cancel hc.ne',one_mul]
    exact pow_le_pow_of_le_one hd.le hu.2.2.1 (by decide)

def returned (P : Estimate E 1 J) (r : Radius) (b : Param) :=
  returnMap E (extent_ge P) r b

/-- One scale-independent family of constants. In particular the
smallness condition on g has no factor involving the collar width. -/
theorem factor (ht : Tame E) :
    ∃ K : ℕ → ℝ, ∃ a : ℕ → ℕ, (∀ n, 0 < K n) ∧
    ∀ (r : Radius) (b : Param) (g : Diff E), Inside g.val r.val →
      ∀ d : ℝ, 0 < d → d ≤ limit P → gauge g (order P) ≤ threshold P*d^17 →
      ∃ w : Word (Diff E), w.length ≤ J ∧ val w = g ∧
        ∀ z ∈ w, Inside z.1.val (r.val+b.val) ∧ Inside z.2.val (r.val+b.val) ∧
          ∀ n, d ≤ P.cut n →
            gauge z.1 n ≤ K n * b.val⁻¹^(a n) * d ∧
            gauge z.2 n ≤ K n * b.val⁻¹^(a n) * gauge g (P.index n) / d^8 := by
  choose L a hL h using return_polynomial (extent_ge P) ht
  let K := fun n => L n * P.C n * 3^(P.index n)
  refine ⟨K,a,?_,?_⟩
  · intro n
    exact mul_pos (mul_pos (zero_lt_one.trans_le (hL n)) (P.positive.2.2 n).2) (by positivity)
  intro r b g hg d hd hu he
  obtain ⟨w,l,v,e⟩ := at_unit P r hg hd hu he
  let R := returned P r b
  refine ⟨onWord R w,by simpa only [onWord,List.length_map] using l,?_,?_⟩
  · exact (val_map R.toMonoidHom w).trans ((congrArg _ v).trans
      (return_target (extent_ge P) r b hg))
  intro z hz
  obtain ⟨u,h₁,rfl⟩ := List.mem_map.mp hz
  obtain ⟨a₁,a₂,b₁,b₂,c⟩ := e u h₁
  refine ⟨return_support _ _ _ a₁,return_support _ _ _ a₂,?_⟩
  intro n hcut
  obtain ⟨p,q⟩ := c n hcut
  have hp := (P.positive.2.2 n).2
  have hl := zero_lt_one.trans_le (hL n)
  have hb := b.property.1
  have hk : 0 ≤ L n * b.val⁻¹ ^ (a n) := by positivity
  constructor
  · apply (h n r b u.1 b₁).trans
    apply (mul_le_mul_of_nonneg_left p hk).trans
    have j : L n * P.C n ≤ K n := le_mul_of_one_le_right
      (mul_nonneg hl.le hp.le) (one_le_pow₀ (by norm_num))
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right j (show 0 ≤ b.val⁻¹^(a n) by positivity)) hd.le)
    exact le_of_eq (by ring)
  · apply (h n r b u.2 b₂).trans
    apply (mul_le_mul_of_nonneg_left q hk).trans
    have j := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (shrink_gauge r g (P.index n)) hp.le)
      (by positivity : 0 ≤ d^8)
    apply (mul_le_mul_of_nonneg_left j hk).trans
    exact le_of_eq (by unfold K; ring)

end HaefligerThurston.Collar
