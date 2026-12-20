import FactorRealScale

/-!
# One smallness threshold for all partial products of the low word

Each commutator contributes four signed factors. Both the residual
word and the inverse argument preceding each increment are products
of this form. The constants depend on the number of entries, never
on the input or scale.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff commutatorElement

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {u v : Disk (Space I)} {r n m : ℕ} {a b : ℝ}

structure BoundsAt (r : ℕ) (a b : ℝ) (v : Disk (Space I)) : Prop where
  tight : Tight v
  base : mass μ (core I) v ≤ a
  high : mass μ r v ≤ b

variable {μ}

namespace BoundsAt

omit [μ.IsAddHaarMeasure] in
lemma enlarge (h : BoundsAt μ r a b u) {A B : ℝ} (ha : a ≤ A) (hb : b ≤ B) :
    BoundsAt μ r A B u := ⟨h.tight,h.base.trans ha,h.high.trans hb⟩

omit [μ.IsAddHaarMeasure] in
lemma a_nonneg (h : BoundsAt μ r a b u) : 0 ≤ a := (mass_nn ..).trans h.base

omit [μ.IsAddHaarMeasure] in
lemma b_nonneg (h : BoundsAt μ r a b u) : 0 ≤ b := (mass_nn ..).trans h.high

end BoundsAt

def flatten : List (Disk (Space I) × Disk (Space I)) → List (Disk (Space I))
  | [] => []
  | (A,B)::l => A::B::A⁻¹::B⁻¹::flatten l

omit [DecidableEq I] in
lemma length_flatten (l : List (Disk (Space I) × Disk (Space I))) :
    (flatten l).length = 4*l.length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with ⟨A,B⟩
    simp only [flatten,List.length_cons,ih]
    omega

omit [DecidableEq I] in
lemma prod_flatten (l : List (Disk (Space I) × Disk (Space I))) :
    (flatten l).prod = word l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with ⟨A,B⟩
    simp only [flatten,List.prod_cons,ih,word,commutatorElement_def,mul_assoc]

namespace Calculus
variable (c : Calculus μ)
omit [μ.IsAddHaarMeasure]

def growth (r n : ℕ) := (2*c.K r)^n
def price (r n : ℕ) := c.growth r (4*n+2) * c.K r

lemma w_pos : 0 < c.W := zero_lt_one.trans_le c.hW
lemma k_pos (r : ℕ) : 0 < c.K r := zero_lt_one.trans_le (c.hK r)

lemma growth_one (r n : ℕ) : 1 ≤ c.growth r n :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (c.hK r))

lemma growth_mono (r : ℕ) {m n : ℕ} (h : m ≤ n) : c.growth r m ≤ c.growth r n :=
  pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (c.hK r)) h

lemma price_one (r n : ℕ) : 1 ≤ c.price r n :=
  one_le_mul_of_one_le_of_one_le (c.growth_one _ _) (c.hK _)

lemma price_small (ha : 0 ≤ a) (h : c.W * (c.price (core I) n * a) ≤ 1) : c.W*a ≤ 1 :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha (c.price_one _ _)) c.w_pos.le).trans h

lemma signed (hr : core I ≤ r) (h : BoundsAt μ r a b u) (e : c.W * a ≤ 1) :
    BoundsAt μ r (c.K (core I)*a) (c.K r*b) u ∧
    BoundsAt μ r (c.K (core I)*a) (c.K r*b) u⁻¹ := by
  have hu := (mul_le_mul_of_nonneg_left h.base c.w_pos.le).trans e
  exact ⟨h.enlarge (le_mul_of_one_le_left h.a_nonneg (c.hK _))
    (le_mul_of_one_le_left h.b_nonneg (c.hK _)),h.tight.inv,
    (c.inv _ le_rfl _ h.tight hu).trans (mul_le_mul_of_nonneg_left h.base (c.k_pos _).le),
    (c.inv _ hr _ h.tight hu).trans (mul_le_mul_of_nonneg_left h.high (c.k_pos _).le)⟩

lemma flat_bounds (hr : core I ≤ r) (e : c.W * a ≤ 1)
    (l : List (Disk (Space I) × Disk (Space I)))
    (h : ∀ z ∈ l, BoundsAt μ r a b z.1 ∧ BoundsAt μ r a b z.2) :
    ∀ w ∈ flatten l, BoundsAt μ r (c.K (core I)*a) (c.K r*b) w := by
  induction l with
  | nil => simp [flatten]
  | cons z l ih =>
    rcases z with ⟨A,B⟩
    obtain ⟨hA,hB⟩ := h _ (List.mem_cons_self ..)
    intro w hw
    simp only [flatten,List.mem_cons] at hw
    rcases hw with rfl|rfl|rfl|rfl|hw
    · exact (c.signed hr hA e).1
    · exact (c.signed hr hB e).1
    · exact (c.signed hr hA e).2
    · exact (c.signed hr hB e).2
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) w hw

lemma flat_product (hr : core I ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (l : List (Disk (Space I))) (h : ∀ w ∈ l, BoundsAt μ r a b w)
    (hl : l.length ≤ n) (he : c.W * (c.growth (core I) n * a) ≤ 1) :
    BoundsAt μ r (c.growth (core I) n * a) (c.growth r n * b) l.prod := by
  induction n generalizing l with
  | zero =>
    have hz := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst l
    simpa only [List.prod_nil,growth,pow_zero,one_mul] using
      (show BoundsAt μ r a b 1 from ⟨tight_one,(mass_one μ _).le.trans ha,(mass_one μ _).le.trans hb⟩)
  | succ n ih =>
    have hp := (zero_le_one.trans (c.growth_one (core I) (n+1)))
    have hq := (zero_le_one.trans (c.growth_one r (n+1)))
    cases l with
    | nil =>
      exact ⟨tight_one,(mass_one μ _).le.trans (mul_nonneg hp ha),
        (mass_one μ _).le.trans (mul_nonneg hq hb)⟩
    | cons v l =>
      have hv := h v (List.mem_cons_self ..)
      have e := (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (c.growth_mono (core I) (Nat.le_succ n)) ha) c.w_pos.le).trans he
      have ht := ih l (fun y hy => h y (List.mem_cons_of_mem _ hy))
        (by simpa using hl) e
      have hv' := hv.enlarge (le_mul_of_one_le_left ha (c.growth_one (core I) n))
        (le_mul_of_one_le_left hb (c.growth_one r n))
      have ev := (mul_le_mul_of_nonneg_left hv'.base c.w_pos.le).trans e
      have et := (mul_le_mul_of_nonneg_left ht.base c.w_pos.le).trans e
      rw [List.prod_cons]
      refine ⟨hv.tight.mul ht.tight,?_,?_⟩
      · apply (c.mul _ le_rfl _ _ hv.tight ht.tight ev et).trans
        apply (mul_le_mul_of_nonneg_left (add_le_add hv'.base ht.base) (c.k_pos _).le).trans
        unfold growth
        rw [pow_succ]
        exact le_of_eq (by ring)
      · apply (c.mul _ hr _ _ hv.tight ht.tight ev et).trans
        apply (mul_le_mul_of_nonneg_left (add_le_add hv'.high ht.high) (c.k_pos _).le).trans
        unfold growth
        rw [pow_succ]
        exact le_of_eq (by ring)

/-- The exact inverse argument of one summand in the low word. -/
lemma argument (hr : core I ≤ r) (e : c.W * (c.price (core I) m * a) ≤ 1)
    {A B : Disk (Space I)} (hA : BoundsAt μ r a b A) (hB : BoundsAt μ r a b B)
    (l : List (Disk (Space I) × Disk (Space I))) (hl : l.length ≤ m)
    (h : ∀ z ∈ l, BoundsAt μ r a b z.1 ∧ BoundsAt μ r a b z.2) :
    BoundsAt μ r (c.price (core I) m * a) (c.price r m * b) ((B*A)⁻¹ * word l) := by
  have ha := hA.a_nonneg
  have hb := hA.b_nonneg
  have hs := c.price_small ha e
  let t := A⁻¹::B⁻¹::flatten l
  have ht : ∀ w ∈ t, BoundsAt μ r (c.K (core I)*a) (c.K r*b) w := by
    intro w hw
    simp only [t,List.mem_cons] at hw
    rcases hw with rfl|rfl|hw
    · exact (c.signed hr hA hs).2
    · exact (c.signed hr hB hs).2
    · exact c.flat_bounds hr hs l h w hw
  have hlen : t.length ≤ 4*m+2 := by
    simp only [t,List.length_cons,length_flatten]
    omega
  have he : (B*A)⁻¹ * word l = t.prod := by
    simp only [t,List.prod_cons,prod_flatten,mul_inv_rev,mul_assoc]
  rw [he,price,price,mul_assoc,mul_assoc]
  unfold price at e
  rw [mul_assoc (c.growth _ _)] at e
  exact c.flat_product hr (mul_nonneg (c.k_pos _).le ha) (mul_nonneg (c.k_pos _).le hb) t ht hlen e

end Calculus
end HaefligerThurston.Factor.Concrete
