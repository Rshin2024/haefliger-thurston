import CollarProfile

/-!
# Polynomial bounds for finite jets on fixed sets

The constants and exponents may depend on the order and the fixed
outer radius. They are chosen before the width or evaluation point.
-/

noncomputable section
namespace HaefligerThurston.Collar
open Rapid Set
open scoped ContDiff

structure Budget where
  c : ℝ
  k : ℕ
  large : 1 ≤ c

namespace Budget

def val (p : Budget) (b : Param) := p.c * (b.val⁻¹)^p.k

lemma width (b : Param) : 1 ≤ b.val⁻¹ := (one_le_inv₀ b.property.1).mpr b.property.2

lemma one (p : Budget) (b : Param) : 1 ≤ p.val b :=
  one_le_mul_of_one_le_of_one_le p.large (one_le_pow₀ (width _))

lemma nn (p : Budget) (b : Param) : 0 ≤ p.val b := zero_le_one.trans (p.one b)

def constant (c : ℝ) := Budget.mk (max 1 c) 0 (le_max_left _ _)

lemma constant_le (c : ℝ) (b : Param) : c ≤ (constant c).val b := by
  simp [constant,val]

def sum (p q : Budget) : Budget := ⟨p.c+q.c,p.k+q.k,by linarith [p.large,q.large]⟩

lemma sum_le (p q : Budget) (b : Param) : p.val b + q.val b ≤ (p.sum q).val b := by
  rw [sum,val,val,val,add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (width b) (Nat.le_add_right _ _))
      (zero_le_one.trans p.large))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (width b) (Nat.le_add_left _ _))
      (zero_le_one.trans q.large))

def product (p q : Budget) : Budget :=
  ⟨p.c*q.c,p.k+q.k,one_le_mul_of_one_le_of_one_le p.large q.large⟩

@[simp] lemma product_val (p q : Budget) (b : Param) :
    (p.product q).val b = p.val b * q.val b := by
  simp only [product,val,pow_add]
  ring

def power (p : Budget) (n : ℕ) : Budget :=
  ⟨p.c^n,p.k*n,one_le_pow₀ p.large⟩

@[simp] lemma power_val (p : Budget) (n : ℕ) (b : Param) :
    (p.power n).val b = (p.val b)^n := by
  simp only [power,val,pow_mul,mul_pow]

end Budget

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

structure Jets (s : Set E) (n : ℕ) (f : Param → E → F) : Prop where
  smooth : ∀ b, ContDiff ℝ ∞ (f b)
  cost : ∃ c : Budget, ∀ b, ∀ x ∈ s, At (f b) n x (c.val b)

namespace Jets
variable {s : Set E} {t : Set F} {n m : ℕ} {f g : Param → E → F}

lemma lower (h : Jets s n f) (hm : m ≤ n) : Jets s m f := by
  obtain ⟨c,hc⟩ := h.cost
  exact ⟨h.smooth,c,fun b x hx => (hc b x hx).mono hm le_rfl⟩

lemma restrict {r : Set E} (h : Jets s n f) (e : r ⊆ s) : Jets r n f := by
  obtain ⟨c,hc⟩ := h.cost
  exact ⟨h.smooth,c,fun b x hx => hc b x (e hx)⟩

lemma add (h : Jets s n f) (k : Jets s n g) :
    Jets s n (fun b x => f b x + g b x) := by
  obtain ⟨c,hc⟩ := h.cost
  obtain ⟨d,hd⟩ := k.cost
  refine ⟨fun b => (h.smooth b).add (k.smooth b),c.sum d,?_⟩
  intro b x hx
  exact (At.add (h.smooth b) (k.smooth b) (hc b x hx) (hd b x hx)).mono le_rfl
    (c.sum_le d b)

lemma neg (h : Jets s n f) : Jets s n (fun b x => -f b x) := by
  obtain ⟨c,hc⟩ := h.cost
  refine ⟨fun b => (h.smooth b).neg,c,?_⟩
  intro b x hx i hi
  change ‖iteratedFDeriv ℝ i (-(f b)) x‖ ≤ _
  rw [iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
  exact hc b x hx i hi

lemma sub (h : Jets s n f) (k : Jets s n g) :
    Jets s n (fun b x => f b x - g b x) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma smul {a : Param → E → ℝ} (h : Jets s n a) (k : Jets s n g) :
    Jets s n (fun b x => a b x • g b x) := by
  obtain ⟨c,hc⟩ := h.cost
  obtain ⟨d,hd⟩ := k.cost
  refine ⟨fun b => (h.smooth b).smul (k.smooth b),
    ((Budget.constant (2^n)).product c).product d,?_⟩
  intro b x hx i hi
  apply (norm_iteratedFDeriv_smul_le (n:=i) (h.smooth b) (k.smooth b) x (by simp)).trans
  rw [Budget.product_val,Budget.product_val]
  have e : (∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)) ≤ (Budget.constant (2^n)).val b := by
    rw [← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hi).trans (Budget.constant_le _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (c.nn b)) (d.nn b))
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j < i+1 := Finset.mem_range.mp hj
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hc b x hx j (by omega)) (by positivity))
    (hd b x hx _ (by omega)) (norm_nonneg _) (mul_nonneg (by positivity) (c.nn b))

lemma mul {f g : Param → E → ℝ} (h : Jets s n f) (k : Jets s n g) :
    Jets s n (fun b x => f b x * g b x) := h.smul k

lemma comp {g : Param → F → H}
    (k : Jets t n g) (h : Jets s n f) (maps : ∀ b, MapsTo (f b) s t) :
    Jets s n (fun b x => g b (f b x)) := by
  obtain ⟨c,hc⟩ := h.cost
  obtain ⟨d,hd⟩ := k.cost
  refine ⟨fun b => (k.smooth b).comp (h.smooth b),
    ((Budget.constant n.factorial).product d).product (c.power n),?_⟩
  intro b x hx i hi
  have top := hd b _ (maps b hx)
  have inner := hc b x hx
  apply (norm_iteratedFDeriv_comp_le (n:=i) (k.smooth b) (h.smooth b) (by simp) x
    (top.mono hi le_rfl) (D:=c.val b) (fun j hj e =>
      (inner j (e.trans hi)).trans (le_self_pow₀ (c.one _) (by omega)))).trans
  rw [Budget.product_val,Budget.product_val,Budget.power_val]
  have he : (i.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
  exact mul_le_mul (mul_le_mul_of_nonneg_right (he.trans (Budget.constant_le _ _)) (d.nn b))
    (pow_le_pow_right₀ (c.one b) hi) (pow_nonneg (c.nn b) _)
    (mul_nonneg (Budget.nn ..) (d.nn b))

lemma fixed {f : E → F} (s : Set E) (hs : IsCompact s)
    (h : ContDiff ℝ ∞ f) (n : ℕ) : Jets s n (fun _ => f) := by
  have cap (i : ℕ) : ∃ c, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ c :=
    hs.exists_bound_of_continuousOn (h.continuous_iteratedFDeriv (m:=i) (by simp)).continuousOn
  choose c hc using cap
  obtain ⟨d,hd⟩ := ((Set.finite_Iic n).image c).exists_le
  exact ⟨fun _ => h,Budget.constant d,fun b x hx i hi =>
    (hc i x hx).trans ((hd _ ⟨i,hi,rfl⟩).trans (Budget.constant_le _ b))⟩

lemma scalar {f : Param → ℝ} (c : Budget) (h : ∀ b, ‖f b‖ ≤ c.val b) (s : Set E) (n : ℕ) :
    Jets s n (fun b _ => f b) := by
  refine ⟨fun _ => contDiff_const,c,?_⟩
  intro b x _ i _
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero]; exact h b
  | succ i => rw [iteratedFDeriv_const_of_ne (by omega : i+1 ≠ 0),Pi.zero_apply,norm_zero]
              exact c.nn b

end Jets
end HaefligerThurston.Collar
